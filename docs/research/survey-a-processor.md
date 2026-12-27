# How to survey a processor

Before a processor gets a model, somebody finds out what there is to build on. The result is one page in this
folder, and it takes one sitting. You do not need to know Lean. If you know the processor or have a board with
it, you are the right person; an AI agent can do it too.

The page answers these questions, each with a link to where the answer comes from. "Not found" is an answer as
well, together with where you looked.

1. **What is it?** The exact name and version of the instruction set, and which chips have it. How long are the
   instructions? Which registers and flags does a program see? In which order do the bytes of a number stand in
   memory?
2. **Where is it written down?** The official manual with its version, whether anybody can get it, and what its
   terms allow. Text and tables of a manual never go into this repository, only links.
3. **Has somebody written it down for a program to read?** Formal models, files from the maker, and
   [Ghidra's descriptions](https://github.com/NationalSecurityAgency/ghidra/tree/master/Ghidra/Processors). For
   each: the licence, what it covers, and what it was compared with.
4. **What runs its code?** Emulators, with the version and the name of the machine to use, and a board that one
   can buy. How does a small program get its results out of each? Try one of them with a program that adds two
   numbers, and write down the commands. Two emulators that share their code count as one.
5. **Which tools are there?** A free compiler, assembler and disassembler, with the commands that worked.
6. **Which instructions do compilers use?** Compile the C functions of
   [the benchmark](../../benchmarks/arithmetic/README.md) with `-O1` and `-O2` and count. Which ones come up
   most, and how many different ones are there?
7. **How does a function get its arguments, and how does it return?** The official description of the calling
   convention, with the registers that have to be what they were.
8. **What is easy to get wrong?** For example flags that an instruction leaves as they were, shifts by more than
   the number of bits, results that the manual leaves open, and modes that change what an instruction does.

It ends with a recommendation: about ten instructions to start with, and what to compare them with.
[Adding a processor](../adding-a-processor.md) says what comes after that.

[Processor models](processor-models.md) has a few lines on most processors to start from. Add your page to the
list in [this folder's README](README.md).
