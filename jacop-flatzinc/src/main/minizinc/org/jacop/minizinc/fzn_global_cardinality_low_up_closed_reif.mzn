%-----------------------------------------------------------------------------%
% Reified global_cardinality_low_up_closed: b holds iff every variable of x
% takes a value of cover and the number of variables taking cover[i] is in
% lbound[i]..ubound[i]. The standard predicate adds the implied condition
% length(x) in sum(lbound)..sum(ubound), which is false when a value is
% repeated in cover, where JaCoP's positive constraint counts the value once.
%-----------------------------------------------------------------------------%
include "global_cardinality_low_up.mzn";

predicate fzn_global_cardinality_low_up_closed_reif(array[int] of var int: x,
                                                    array[int] of int: cover,
                                                    array[int] of int: lbound,
                                                    array[int] of int: ubound,
                                                    var bool: b) =
    b <-> (forall (i in index_set(x)) (x[i] in {d | d in cover}) /\
           global_cardinality_low_up(x, cover, lbound, ubound));
