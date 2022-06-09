#!/bin/bash 

# options passed to `find` for locating relevant source files
FIND_OPTS=( . -name '*.v' ! -name '*#*' ! -path './.git/*' ! -path './with-proof-state/*' ! -path './clocks/*' ! -path './ASchedMod/*' ! -path './classic/*'
	  ! -path './results/*' ! -path './Scheduler/*_old*' ! -path './analysis/*' ! -path './behavior/*' ! -path './model/*' ! -path './util/*' ! -path './EDF_sched/*' ! -path './clocksLocal/*' ! -path './Scheduler/*_legacy*' ! -path './Scheduler/Version1/*' ! -path './Scheduler/Version2/*' ! -path './Scheduler/Version24/*' ! -path './Scheduler/Version28/*' ! -path './Scheduler/Version2/*' ! -path './Scheduler/Version3/*' )

while ! [ -z "$1" ]
do
    case "$1" in
        --without-classic)
            FIND_OPTS+=( ! -path './classic/*' )
            ;;
        --only-classic)
            FIND_OPTS+=( ! -path './analysis/*' ! -path './behavior/*' ! -path './model/*'  ! -path './results/*')
            ;;
        *)
            echo "Unrecognized option: $1"
            exit 1
            ;;
    esac
    shift
done

FIND_OPTS+=( -print )

# Compile all relevant *.v files
coq_makefile -f _CoqProject $(find "${FIND_OPTS[@]}" | scripts/module-toc-order.py ) -o Makefile

# Patch HTML target to switch out color, and 
# so that it parses comments and has links to ssreflect.
# Also include Makefile.coqdocjs for 'htmlpretty' documentation target.
patch -s < scripts/Makefile.patch
