(* The guard condition delays recursive calls that a redex might erase. A term
   which is only stuck on a constant without a body can become a redex when a
   module operation provides the body, so it is not allowed to hide a call. *)

Module Type Sig. Parameter a : (nat -> nat) -> nat. End Sig.
Module Impl. Definition a (f : nat -> nat) := f 0. End Impl.

(* The call is illegal once the body is known. *)
Fail Fixpoint rec (n : nat) := let _ := Impl.a rec in 0.

Module F (X : Sig).
  Fail Fixpoint rec (n : nat) := let _ := X.a rec in 0.
  (* not a problem when the call is fine *)
  Fixpoint rec (n : nat) := match n with 0 => 0 | S m => X.a (fun _ => rec m) end.
End F.

Module N := F Impl.
Module B. Definition a (f : nat -> nat) := f 0. Include F. End B.

(* Opaque constants can also be implemented by something else. *)

Module Type SigOpaque.
  Definition a : (nat -> nat) -> nat.
  Proof. exact (fun _ => 0). Qed.
  Fail Fixpoint rec (n : nat) := let _ := a rec in 0.
End SigOpaque.

Module FOpaque (X : SigOpaque).
  Fail Fixpoint rec (n : nat) := let _ := X.a rec in 0.
End FOpaque.

(* No functor is needed. *)

Module Type WithDefinition.
  Parameter a : (nat -> nat) -> nat.
  Fail Fixpoint rec (n : nat) := let _ := a rec in 0.
End WithDefinition.

Declare Module W : WithDefinition with Definition a := fun f : nat -> nat => f 0.

(* The body of a functor can become a part of a module type. *)

Module Type Empty. End Empty.

Module G (X : Empty).
  Parameter a : (nat -> nat) -> nat.
  Fail Fixpoint rec (n : nat) := let _ := a rec in 0.
  Definition b : (nat -> nat) -> nat.
  Proof. exact (fun _ => 0). Qed.
  Fail Fixpoint rec (n : nat) := let _ := b rec in 0.
End G.

Module Type IncludeG. Declare Module X : Empty. Include G X. End IncludeG.
Declare Module I : IncludeG
  with Definition a := (fun f : nat -> nat => f 0)
  with Definition b := (fun f : nat -> nat => f 0).

(* All sorts of redexes can be stuck. *)

From Corelib Require Import PrimInt63 PrimArray.

Module Type Redexes.
  Parameter n : nat.
  Parameter i : int.
  Parameter t : array nat.
  Parameter p : nat * nat.
End Redexes.

Module FRedexes (X : Redexes).
  Fail Fixpoint rec x {struct x} :=
    let _ := match X.n with 0 => 0 | S n => rec n end in 0.
  Fail Fixpoint rec x {struct x} :=
    let _ := (fix g (h : nat -> nat) (y : nat) {struct y} : nat :=
                match y with 0 => 0 | S y' => g (fun z => h z) y' + h y' end) rec X.n in 0.
  Fail Fixpoint rec (x : nat) : nat :=
    let _ := match (if PrimInt63.eqb X.i 0 then 1 else 0) with 0 => 0 | S k => rec k end in 0.
  Fail Fixpoint rec (x : nat) : nat :=
    let _ := match PrimArray.get X.t 0 with 0 => 0 | S k => rec k end in 0.
  Fail Fixpoint rec (x : nat) : nat :=
    let _ := match fst X.p with 0 => 0 | S k => rec k end in 0.
End FRedexes.

(* With definitional UIP, a match can also be stuck on its indices. *)

Set Definitional UIP.
Inductive seq (a : nat) : nat -> SProp := srefl : seq a a.
Unset Definitional UIP.

Inductive box (n : nat) : Set := Box : nat -> box n.

Module Type Indices. Parameter a : nat. Parameter b : nat. End Indices.

Module FIndices (X : Indices).
  Fail Fixpoint rec (x : nat) (e : seq X.a X.b) {struct x} : nat :=
    let _ := match (match e in seq _ y return box y with srefl _ => Box X.a x end) with
             | Box _ k => rec k e
             end in 0.
End FIndices.

(* The size of a term can also depend on a constant without a body. Here it is
   not known that the inner [match] is a subterm of [l], and it does not help: if
   it was a subterm, then the size of [y] would be known, and too large. *)

Inductive tree := node : list tree -> tree.

Module Type SigSize. Parameter K : list tree -> list tree. End SigSize.
Module ImplSize. Definition K (l : list tree) := l. End ImplSize.

Module FSize (X : SigSize).
  Fail Fixpoint f (t : tree) {struct t} : nat := match t with node l => 0 end
  with g (l : list tree) {struct l} : nat :=
    (fun _ : nat => 0)
      (match (match l with nil => X.K l | cons _ _ => l end) with
       | nil => 0
       | cons y _ => f y
       end).
End FSize.

Fail Fixpoint f (t : tree) {struct t} : nat := match t with node l => 0 end
with g (l : list tree) {struct l} : nat :=
  (fun _ : nat => 0)
    (match (match l with nil => ImplSize.K l | cons _ _ => l end) with
     | nil => 0
     | cons y _ => f y
     end).
