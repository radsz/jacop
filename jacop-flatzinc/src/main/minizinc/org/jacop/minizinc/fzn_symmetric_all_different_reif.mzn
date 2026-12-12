%-----------------------------------------------------------------------------%
% Reified symmetric_all_different: x is an involution of index_set(x). The
% standard reified decomposition leaves out that every x[i] is an index of x
% (symmetric_all_different([0]) over 1..1 is false, as inverse(x, x) says).
%-----------------------------------------------------------------------------%
include "all_different.mzn";

predicate fzn_symmetric_all_different_reif(array[int] of var int: x, var bool: b) =
    b <-> (forall (i in index_set(x)) (x[i] in index_set(x)) /\ all_different(x) /\
           forall (i, j in index_set(x) where i != j) (x[i] = j -> x[j] = i));
