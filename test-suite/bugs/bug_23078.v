(* The guard condition is not invariant by conversion, and module subtyping is up
   to conversion. So the guard condition must not unfold the constants of functor
   parameters, or [F M] below is accepted but its [f] is not guarded: rocqchk
   rejects it, and its evaluation can loop. *)

Module Type Sig. Definition K (g : nat -> nat) (m : nat) := g m. End Sig.
Module Impl. Definition K (g : nat -> nat) (m : nat) := (fun _ : nat => g m) (g (S m)). End Impl.
Module Good. Definition K (g : nat -> nat) (m : nat) := g m. End Good.

Check eq_refl : Impl.K = Good.K.
Fail Fixpoint f n := match n with 0 => 0 | S m => Impl.K f m end.
Fixpoint f n := match n with 0 => 0 | S m => Good.K f m end.

Module F (X : Sig).
  Fail Fixpoint f n := match n with 0 => 0 | S m => X.K f m end.

  (* in an opaque proof *)
  Lemma f : nat -> nat.
  Proof. Fail exact (fix f n := match n with 0 => 0 | S m => X.K f m end). exact (fun n => n). Qed.

  (* through another definition of the functor *)
  Definition K g m := X.K g m.
  Fail Fixpoint f' n := match n with 0 => 0 | S m => K f' m end.

  (* through a functor application *)
  Module G (Y : Sig). Definition K g m := Y.K g m. End G.
  Module GX := G X.
  Module GGood := G Good.
  Fail Fixpoint f' n := match n with 0 => 0 | S m => GX.K f' m end.
  Fixpoint f' n := match n with 0 => 0 | S m => GGood.K f' m end.
End F.

Module N := F Impl.

(* The definition can be in a submodule, and it can be known to be an alias. *)

Module Type Sub. Module N := Good. Definition K := Good.K. End Sub.

Module FSub (X : Sub).
  Fail Fixpoint f n := match n with 0 => 0 | S m => X.N.K f m end.
  Fail Fixpoint f n := match n with 0 => 0 | S m => X.K f m end.
End FSub.

Module Impl'. Module N := Impl. Definition K := Impl.K. End Impl'.
Module NSub := FSub Impl'.

(* Declared modules *)

Module Type WithModule.
  Declare Module N : Sig.
  Fail Fixpoint f n := match n with 0 => 0 | S m => N.K f m end.
End WithModule.

Declare Module W : WithModule with Module N := Impl.

(* The definition can have other shapes. *)

Module Type Shapes.
  Definition pair : nat * ((nat -> nat) -> nat -> nat) := (0, fun g m => g m).
  Definition body (g : nat -> nat) n := match n with 0 => 0 | S m => g m end.
End Shapes.

Module FShapes (X : Shapes).
  Fail Fixpoint f n := match n with 0 => 0 | S m => match X.pair with (_, h) => h f m end end.
  Fail Definition f := fix f n {struct n} := X.body f n.
End FShapes.

(* Cofixpoints *)

CoInductive stream := Cons : nat -> stream -> stream.

Module Type SigCofix. Definition K s := Cons 0 s. End SigCofix.

Module FCofix (X : SigCofix).
  Fail CoFixpoint c := X.K c.
  (* fine in the arguments of the corecursive call *)
  CoFixpoint c s := Cons 0 (c (X.K s)).
End FCofix.

(* [with Definition] checks that the bodies are convertible, but it does not
   change the one that [f] relies on. *)

Module Type WithDefinition.
  Definition K (g : nat -> nat) (m : nat) := g m.
  Fixpoint f n := match n with 0 => 0 | S m => K f m end.
End WithDefinition.

Declare Module D : WithDefinition with Definition K := Impl.K.

Goal D.K = Impl.K.
Proof.
  unfold D.K at 1. match goal with |- (fun g m => g m) = _ => reflexivity end.
Qed.

Fail Declare Module D' : WithDefinition with Definition K := fun g m => g (S m).

(* The recursive structure of an inductive type is not invariant by conversion
   either. *)

Unset Elimination Schemes.
Inductive T (A : Type) : Type := t0 : T A | t1 : (A -> T A) -> T A.

Module Type SigInd. Inductive I : Type := C : T ((fun _ : Type => nat) I) -> I. End SigInd.
Module ImplInd. Inductive I : Type := C : T nat -> I. End ImplInd.

Module FInd (X : SigInd).
  Fixpoint f x := match x with X.C l => g l end
  with g (l : T nat) := match l with t0 _ => 0 | t1 _ h => g (h 0) end.
End FInd.

Fail Module NInd := FInd ImplInd.

(* Everything else about parameters can be used. *)

Module Type Sig'.
  Definition t := nat.
  Definition S := S.
  Definition map (g : t -> t) (m : t) := g m.
  Parameter op : t -> t -> t.
  Parameter le : t -> t -> bool.
End Sig'.

Module F' (X : Sig').
  Import X.

  (* the type of the structural argument *)
  Fixpoint f (n : t) : t := match n with 0 => 0 | Datatypes.S m => op m (map S (f m)) end.

  (* the size of a match does not depend on what is matched *)
  Fixpoint g (n : t) : t :=
    match n with
    | 0 => 0
    | Datatypes.S m => op n (g (if le n (map S m) then m else Nat.pred m))
    end.

  Check eq_refl : f (map S 0) = op 0 1.
End F'.

(* A fixpoint that was accepted without checking its guard can have abstractions
   that are hidden for the guard condition of another one. *)

Module Type SigId. Definition id (g : nat -> nat) := g. End SigId.

Module FUnchecked (X : SigId).
  Unset Guard Checking.
  Fixpoint g : nat -> nat := X.id (fun n => n).
  Set Guard Checking.
  Fixpoint f n := match n with 0 => 0 | S m => g m + f m end.
  Fail Fixpoint f' n := match n with 0 => 0 | S m => f' (g m) end.
End FUnchecked.
