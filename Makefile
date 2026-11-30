PAPERS := $(wildcard papers/*/paper.tex)
PDFS := $(PAPERS:.tex=.pdf)

.PHONY: all papers collection proofs audit
all: papers proofs
papers: $(PDFS)

collection: papers
	python3 build_collection.py

papers/%/paper.pdf: papers/%/paper.tex papers/folio-style.tex
	cd $(@D) && tectonic paper.tex

proofs:
	lake build

audit: proofs
	lake env lean Audit.lean
