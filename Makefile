PAPERS := $(wildcard papers/*/paper.tex)
PDFS := $(PAPERS:.tex=.pdf)

.PHONY: all papers proofs audit
all: papers proofs
papers: $(PDFS)

papers/%/paper.pdf: papers/%/paper.tex papers/folio-style.tex
	cd $(@D) && tectonic paper.tex

proofs:
	lake build

audit: proofs
	lake env lean Audit.lean
	lake env lean FurtherAudit.lean
