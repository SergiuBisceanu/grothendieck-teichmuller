PAPERS := $(wildcard papers/*/paper.tex)
PDFS := $(PAPERS:.tex=.pdf)
TECTONIC ?= tectonic

.PHONY: all papers proofs audit
all: papers proofs
papers: $(PDFS)

papers/%/paper.pdf: papers/%/paper.tex papers/folio-style.tex
	cd $(@D) && $(TECTONIC) --untrusted paper.tex

proofs:
	lake build

audit: proofs
	lake env lean -DwarningAsError=true Audit.lean
