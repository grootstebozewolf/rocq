(* The error message says when a recursive call is illegal only because of a
   constant that is not unfolded. *)

Module Type T.
  Definition K (g : nat -> nat) (m : nat) := g m.
  Parameter a : (nat -> nat) -> nat.
  Parameter h : nat -> nat.
End T.

Module F (X : T).
  Fail Fixpoint f n := match n with 0 => 0 | S m => X.K f m end.
  Fail Fixpoint f n := match n with 0 => 0 | S m => f (X.h m) end.
  Fail Fixpoint f n := match n with 0 => 0 | S m => X.a f end.
End F.

Set Definitional UIP.
Inductive seq (a : nat) : nat -> SProp := srefl : seq a a.
Inductive box (n : nat) : Set := Box : nat -> box n.
Module Type I. Parameter a : nat. Parameter b : nat. End I.
Module G (X : I).
  Fail Fixpoint f n (e : seq X.a X.b) {struct n} : nat :=
    match (match e in seq _ y return box y with srefl _ => Box X.a n end) with Box _ k => f k e end.
End G.

Lemma opaque : (nat -> nat) -> nat. Proof. exact (fun g => 0). Qed.
Fail Fixpoint f n := match n with 0 => 0 | S m => opaque f end.

(* nothing to add here *)
Fail Fixpoint f n := match n with 0 => 0 | S m => f n end.
