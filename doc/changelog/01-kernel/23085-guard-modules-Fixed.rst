- **Fixed:**
  the guard condition relied on definitions that module operations can replace
  by convertible ones, or on the absence of a definition. After a functor
  application, `with Definition`, `with Module` or :cmd:`Include`, some fixpoints
  were not guarded anymore: their evaluation could loop and `rocqchk` rejected
  them. Now, the guard condition does not unfold the constants of functor
  parameters and declared modules, and a recursive call cannot be hidden behind
  a constant that has no transparent definition, see
  :ref:`guard-condition-modules`
  (`#23085 <https://github.com/rocq-prover/rocq/pull/23085>`_,
  fixes `#22587 <https://github.com/rocq-prover/rocq/issues/22587>`_
  and `#23078 <https://github.com/rocq-prover/rocq/issues/23078>`_,
  written by an LLM, for Jeroen Bloemscheer).
