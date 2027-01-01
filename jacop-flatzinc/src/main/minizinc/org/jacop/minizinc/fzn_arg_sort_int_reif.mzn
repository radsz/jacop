%-----------------------------------------------------------------------------%
% Reified arg_sort: p lists the indices of x in the order of their values, ties
% by index. The standard reified decomposition leaves out that every p[j] is an
% index of x, which it only implies through x[p[j]] for two or more elements
% (arg_sort([x], [0]) is false, as JaCoP's positive predicate says).
%-----------------------------------------------------------------------------%
include "all_different.mzn";

predicate fzn_arg_sort_int_reif(array[int] of var int: x,
                                array[int] of var int: p,
                                var bool: b) =
    b <-> (forall (j in index_set(p)) (p[j] in index_set(x)) /\
           all_different(p) /\
           forall (j in 1..length(x) - 1) (
             x[p[j]] <= x[p[j + 1]] /\ (x[p[j]] == x[p[j + 1]] -> p[j] < p[j + 1])
           ));
