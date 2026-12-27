# Run make -C examples/qlink -j2 from the project root after lake build.
LLVQM ?= ../../bin/llvqm
SOURCES := Bell.llq Prepare.llq
OBJECTS := $(SOURCES:.llq=.oq)

a.out: $(OBJECTS)
	$(LLVQM) Bell.oq -I . --entry bell -o $@

# Make reads these edges before scheduling the very first parallel build.
imports.d: $(SOURCES) Makefile
	$(LLVQM) -M -I . -MF $@ $(SOURCES)

%.oq: %.llq
	$(LLVQM) -c -MD -MP -I . $< -o $@

$(OBJECTS): | imports.d
-include imports.d $(OBJECTS:.oq=.d)
