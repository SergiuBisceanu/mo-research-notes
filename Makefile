PAPERS := $(wildcard papers/*/paper.tex)
PDFS := $(PAPERS:.tex=.pdf)

.PHONY: all papers proofs audit
all: papers proofs
papers: $(PDFS)

papers/%/paper.pdf: papers/%/paper.tex papers/folio-style.tex
	cd $(@D) && tectonic paper.tex

papers/gauss-cubic-units/paper.pdf: $(wildcard papers/gauss-cubic-units/figures/*.jpg) \
    papers/gauss-cubic-units/table.tex papers/gauss-cubic-units/rows.tex papers/gauss-cubic-units/curve.tex

papers/gauss-cubic-units/lattice.pdf: papers/gauss-cubic-units/lattice.tex papers/gauss-cubic-units/rows.tex
	cd $(@D) && tectonic lattice.tex

papers/brownian-geometry/paper.pdf: $(wildcard papers/brownian-geometry/figures/*.pdf)

proofs:
	lake build

audit: proofs
	lake env lean Audit.lean
	lake env lean FurtherAudit.lean
	lake env lean -DwarningAsError=true checks/short-groups/Audit.lean
	lake env lean -DwarningAsError=true checks/gauss/Audit.lean
	lake env lean -DwarningAsError=true checks/brownian-geometry/Audit.lean

.PHONY: replay-short-groups
replay-short-groups:
	lake build ShortGroups
	lake env lean -DwarningAsError=true checks/short-groups/Audit.lean
	lake env lean -DwarningAsError=true --run checks/short-groups/Replay.lean

.PHONY: replay-gauss
replay-gauss:
	lake build Gauss
	lake env lean -DwarningAsError=true checks/gauss/Audit.lean
	lake env lean -DwarningAsError=true --run checks/gauss/Replay.lean

.PHONY: replay-brownian-geometry
replay-brownian-geometry:
	lake build BrownianGeometry
	lake env lean -DwarningAsError=true checks/brownian-geometry/Audit.lean
	lake env lean -DwarningAsError=true --run checks/brownian-geometry/Replay.lean
