"""Assemble the nine standalone papers, retaining citations and PDF bookmarks."""
import re
from io import BytesIO
from pathlib import Path
from xml.sax.saxutils import escape

from pypdf import PdfReader, PdfWriter
from pypdf.annotations import Link
from pypdf.generic import Fit, NameObject
from reportlab.lib.colors import HexColor
from reportlab.lib.styles import ParagraphStyle
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfgen.canvas import Canvas
from reportlab.platypus import Paragraph

ROOT = Path(__file__).resolve().parent
PROJECT = "https://github.com/SergiuBisceanu/mo-research-notes"
AUTHOR = "Sergiu Alexandru Bîsceanu"
TITLE = "Research notes from MathOverflow"


def papers():
    table = re.findall(r"^\| \[([^\]]+)\]\((papers/[^)]+/paper\.pdf)\) \| (.+?) \|",
                       (ROOT / "README.md").read_text(), re.MULTILINE)
    if len(table) != 9:
        raise ValueError("Expected nine papers in the README contents")
    return [(title, PdfReader(ROOT / path), summary) for title, path, summary in table]


def cover(articles):
    # Palatino is supplied with macOS. Other systems can use PDF's built-in serif.
    font = "Times-Roman"
    palatino = Path("/System/Library/Fonts/Palatino.ttc")
    if palatino.is_file():
        pdfmetrics.registerFont(TTFont("Palatino", str(palatino), subfontIndex=0))
        font = "Palatino"
    pdf = BytesIO()
    canvas = Canvas(pdf, pagesize=(612, 792), invariant=True)
    ink, gray, teal = "#242523", "#50514b", "#006571"

    def text(x, y, value, size, color=ink):
        canvas.setFillColor(HexColor(color))
        canvas.setFont(font, size)
        canvas.drawString(x, y, value)

    def paragraph(x, y, value, size, width, leading, color):
        style = ParagraphStyle("folio", fontName=font, fontSize=size, leading=leading,
                               textColor=HexColor(color))
        item = Paragraph(escape(value), style)
        _, height = item.wrap(width, 700)
        item.drawOn(canvas, x, y - height)
        return y - height

    text(59, 721, TITLE, 25.5)
    text(60, 694, AUTHOR, 12)
    text(60, 675, "@SergiuBisceanu", 10, teal)
    canvas.linkURL("https://github.com/SergiuBisceanu", (60, 672, 150, 684))
    paragraph(60, 647,
              "These nine papers grew out of answers on MathOverflow. Each links to "
              "the original discussion. Its Lean proof and LaTeX source are collected "
              "in the repository.", 11.2, 480, 14.4, gray)
    text(60, 589, "Contents", 14.5)
    canvas.setStrokeColor(HexColor("#a8a99d"))
    canvas.setLineWidth(.45)
    canvas.line(60, 579, 552, 579)
    links = []
    first, y = 1, 559
    for title, reader, summary in articles:
        bottom = paragraph(60, y + 5, title, 12.4, 452, 14.3, ink)
        canvas.setFont(font, 11)
        canvas.setFillColor(HexColor(teal))
        canvas.drawRightString(552, y - 5, str(first + 1))
        bottom = paragraph(60, bottom - 3, summary, 9.5, 464, 11.3, gray)
        links.append((first, (58, bottom - 3, 553, y + 8)))
        y = min(y - 46, bottom - 15)
        first += len(reader.pages)
    if y <= 56:
        raise ValueError("The contents exceed the cover")
    canvas.line(60, 55, 552, 55)
    text(60, 36, "Papers, original answers and formal proofs", 9)
    canvas.setFillColor(HexColor(teal))
    canvas.setFont(font, 9)
    canvas.drawRightString(552, 36, PROJECT.removeprefix("https://"))
    canvas.linkURL(PROJECT, (342, 31, 554, 47))
    canvas.showPage()
    canvas.save()
    pdf.seek(0)
    return PdfReader(pdf), links


def resolve_destinations(reader):
    # Different articles reuse LaTeX names such as section.1 and cite.answer.
    # Convert these to page references before appending each document.
    names = reader.named_destinations
    for page in reader.pages:
        for reference in page.get("/Annots", []):
            annot = reference.get_object()
            action = annot.get("/A")
            if action and action.get("/S") == "/GoTo":
                dest = action.get("/D")
                if isinstance(dest, str) and dest in names:
                    action[NameObject("/D")] = names[dest].dest_array
            dest = annot.get("/Dest")
            if isinstance(dest, str) and dest in names:
                annot[NameObject("/Dest")] = names[dest].dest_array


def main():
    articles = papers()
    front, links = cover(articles)
    writer = PdfWriter()
    writer.append(front, import_outline=False)
    writer.add_outline_item("Contents", 0)
    for (title, reader, _), (first, rect) in zip(articles, links):
        resolve_destinations(reader)
        writer.append(reader, import_outline=False)
        parent = writer.add_outline_item(title, first)
        for dest in reader.outline:
            if isinstance(dest, list):
                continue
            index = reader.get_destination_page_number(dest)
            if dest.title and index is not None and index >= 0:
                writer.add_outline_item(dest.title, first + index, parent)
        writer.add_annotation(0, Link(rect=rect, target_page_index=first, fit=Fit.fit()))
    writer.add_metadata({"/Title": TITLE, "/Author": AUTHOR,
                         "/Subject": "Nine research notes and their original MathOverflow discussions"})
    writer.write(ROOT / "mo-research-notes.pdf")


if __name__ == "__main__":
    main()
