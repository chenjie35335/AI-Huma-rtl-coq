From Coq Require Import List ZArith Bool Lia PrimString Permutation.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutInitial HumaDutInitialSweep HumaDutInitialBoot HumaDutInitialOrder
 HumaDutDivChecks HumaDutDivTotal HumaDutInputState HumaDutEdge HumaDutFrame.
From Huma Require Import HumaDutInitialPass HumaDutEdgeState.
From Huma Require Import HumaDutInput HumaDutRun HumaDutRetire.
Module DutEnvironment.
Import DutInitial DutRun.
Definition admissible start env k :=
 exists ins rows,unpack_pages inputs=Some ins /\ unpack_pages cells=Some rows /\
 Forall (DutTrace.defined start) (DutTrace.regs rows) /\
 DutTrace.signal (env O) reset_n_id 1 0 /\
 forall j,(j<=k)%nat -> Forall (DutTrace.defined (env j)) ins.
(* Discharge this against the emitted assume list. A new assumption invalidates
   the certificate and requires an explicit environmental condition. *)
Lemma no_assumptions : assume_ports=[].
Proof. reflexivity. Qed.
Lemma gates s : Forall (DutTrace.guarded s) assume_ports.
Proof. rewrite no_assumptions. constructor. Qed.
Lemma necessary start env trace k :
 DutTrace.legal start env trace k -> admissible start env k.
Proof.
 intros (m & ins & outs & rows & _ & I & _ & R & A & B & S).
 exists ins,rows. refine (conj I (conj R (conj A (conj B _)))).
 intros j J. exact (proj1 (S j J)).
Qed.
Theorem exact_inputs : advances -> forall start env,exists trace,forall k,
 (DutTrace.legal start env trace k <-> admissible start env k).
Proof.
 intros A start env. destruct initialized as (m & ins & outs & rows & R).
 exists (snapshots m ins rows start env). intro k. split;[apply necessary|].
 intros (xs & ys & X & Y & F & S & V). pose proof R as (_ & I & _ & C & _).
 rewrite I in X. rewrite C in Y. injection X as <-. injection Y as <-.
 exact (run _ _ _ _ R _ _ F S k (A _ _ _ _ R) V).
Qed.
Lemma sync start env trace k :
 DutTrace.legal start env trace k ->
 exists b,DutTrace.signal (env k) reset_n_id 1 (Z.b2z b) /\
 DutTrace.signal (fst (trace k)) PhysicalGuard.running 1 (Z.b2z b).
Proof.
 intro L. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [A D]]].
 destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
 change (0<=z<2) in B.
 assert (T:exists b,z=Z.b2z b).
 { assert (z=0 \/ z=1) as [-> | ->] by lia;[exists false|exists true];reflexivity. }
 destruct T as [b ->]. exists b. split;[exact (conj B Z)|].
 exact (Retire.reset_path d _ b H (eq_trans (A _ _ _ Retire.reset_row) Z)).
Qed.
Theorem released : advances ->
 exists start env trace,
 (forall k,DutTrace.legal start env trace k) /\
 (forall k,let x:=Z.b2z (negb (Nat.eqb k O)) in
   DutTrace.signal (env k) reset_n_id 1 x /\
   DutTrace.signal (fst (trace k)) PhysicalGuard.running 1 x).
Proof.
 intro A. destruct (pulse_trace A) as (start & env & trace & Z & H & L).
 exists start,env,trace. split;[exact L|]. intro k.
 destruct (sync _ _ _ _ (L k)) as [b [R G]].
 destruct k as [|j].
 - rewrite (Retire.unique _ _ _ _ _ R Z) in G. exact (conj Z G).
 - rewrite (Retire.unique _ _ _ _ _ R (H j)) in G. exact (conj (H j) G).
Qed.
End DutEnvironment.
