%-----------------------------------------------------------------------------%
% Reified cumulatives: jacop_cumulatives and jacop_cumulative_optional have no
% reified versions, so a reified or half-reified use takes the decomposition of
% the standard library.
%-----------------------------------------------------------------------------%
include "fzn_cumulatives_decomp.mzn";

predicate fzn_cumulatives_reif(array[int] of var int: start,
                               array[int] of var int: duration,
                               array[int] of var int: resource,
                               array[int] of var int: machine,
                               array[int] of var int: bound,
                               bool: is_upper_bound,
                               int: min_machine,
                               var bool: b) =
    b <-> fzn_cumulatives_decomp(start, duration, resource, machine, bound, is_upper_bound);
