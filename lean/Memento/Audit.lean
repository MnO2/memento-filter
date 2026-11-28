import Memento.Filter

/-!
# Axiom audit

Prints the axioms each headline theorem depends on. A proof containing `sorry`
would list `sorryAx` here; `scripts/check-lean.sh` fails the build if it does.
-/

open Memento

#print axioms le_iff_lex
#print axioms rangeWith_probe_iff
#print axioms Tracks.remove
#print axioms parseRun_encode
#print axioms Box.query_eq
#print axioms layout_run
#print axioms match_iff
#print axioms physProbe_table
#print axioms query_iff
#print axioms filter_no_false_negatives
#print axioms filter_no_false_negatives_capped
#print axioms filter_positive_is_collision
