%-----------------------------------------------------------------------------%
% Reified all_different of optional integers: jacop_alldifferent_opt has no
% reified version, so a reified or half-reified use takes the decomposition of
% the standard library (absent values are not compared).
%-----------------------------------------------------------------------------%
include "alldifferent_except.mzn";
include "alldifferent_except_0.mzn";

predicate fzn_all_different_int_opt_reif(array[int] of var opt int: x, var bool: b) =
    if had_zero(x) /\ lb_array(x) = -infinity then
      % no value lies below an unbounded domain: compare the present values pairwise
      b <-> forall (i, j in index_set(x) where i < j)
              (occurs(x[i]) /\ occurs(x[j]) -> deopt(x[i]) != deopt(x[j]))
    elseif had_zero(x) then
      let {
        int: dummy = lb_array(x) - 1;
        array[int] of var int: xx = [x[i] default dummy | i in index_set(x)];
      } in b <-> alldifferent_except(xx, {dummy})
    else
      let {
        array[int] of var int: xx = [x[i] default 0 | i in index_set(x)];
      } in b <-> alldifferent_except_0(xx)
    endif;
