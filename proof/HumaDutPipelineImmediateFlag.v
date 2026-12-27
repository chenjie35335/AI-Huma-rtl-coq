From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutWbRobMask HumaDutTrapLogic.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutGprPermitEval.
From Huma Require Import HumaDutGprPermitPins.
Import GprPermitTree GprPermitFast GprPermitEval.

From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutCsrPathIqOperandVec HumaDutStqFastTypePins HumaDutStqFastTypeTree.
From Huma Require Import HumaDutCsrPathIqOperandImmOp HumaDutGprLastImmPins HumaDutPc
 HumaDutTrapLogic.
Module PipelineImmediateFlag.
Import GprPositivePins GprPositiveBit GprPositiveOp.
Definition supported o:=o=19 \/ o=23 \/ o=55.
Definition possible o:=supported o \/ o=103 \/ o=111.
Definition index o:=if o=?19 then 0%nat else if o=?23 then 1%nat else if o=?55 then 2%nat else if o=?103 then 4%nat else 5%nat.
Definition direct_at i o:=nth (index o) (direct (port i)) (L 0 0 0).
Local Opaque GprPermitFast.drives_b.
Lemma locate f q v ks ls n o : simple f q v ks ls=true -> nth_error ks n=Some o ->
 drives_b f (nth n ls (L 0 0 0)) 1 (test q o)=true.
Proof.
 revert ks ls. induction n;intros [|k ks] [|l ls] E D;try discriminate.
 - cbn in D. inversion D;subst. exact (proj1 (andb_prop _ _ (proj1 (andb_prop _ _ E)))).
 - exact (IHn ks ls (proj2 (andb_prop _ _ E)) D).
Qed.
Lemma checked i o : (i<8)%nat -> possible o ->
 let x:=GprPermitPins.port i in let r:=direct_at i o in
 drives_b (WbRobMask.cache ps) r 1 (test (queue x) o)=true /\
 CsrPathIqOperandVec.enabled 12 (bits x) (id r)=true.
Proof.
 intros I O. split.
 - pose proof (proj1 (GprPositivePins.wires _ I)) as R. unfold route in R. cbv zeta in R.
   rewrite !andb_true_iff in R.
   destruct R as [[[[[[[[[[[A _] _] _] _] _] _] _] _] _] _] _].
   exact (locate _ _ _ _ _ (index o) o A ltac:(destruct O as [[->|[->| ->]]|[->| ->]];reflexivity)).
 - destruct O as [[->|[->| ->]]|[->| ->]];do 8 (destruct i;[vm_compute;reflexivity|]);lia.
Qed.
Lemma needed d st i : observed d st -> (i<8)%nat ->
 let x:=GprPermitPins.port i in let o:=code st (queue x) in
 possible o -> Z.testbit (word st (id (root (bits x)))) 12=true.
Proof.
 intros H I x o J.
 destruct (GprPermitPins.each _ I) as (Q&_&_&Tree&_). fold x in Q,Tree.
 destruct (checked _ _ I J) as (C&W).
 pose proof (opcode _ _ H _ Q _ _ C ltac:(unfold possible,supported in J;lia)) as R. fold o in R. rewrite Z.eqb_refl in R.
 exact (CsrPathIqOperandVec.set 12 ltac:(lia) _ _ H _ _ _ Tree W R).
Qed.
Import StqFastTypeTree GprLastImmPins.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma control q l : atwidth q 43 -> drives l 1 (test q 115) -> possible (code st q) -> B (id l) false.
Proof.
  intros Q D E.
  destruct (good_tap d st H 7 (t q 43 11) ltac:(lia)
    ltac:(split;[exact Q|cbn [t offset size];lia])) as [V F].
  fold (code st q) in F.  apply (compute _ _ H _ _ _ _ _ _ D).
  unfold ev,test,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in F. rewrite F. destruct E as [[->|[->| ->]]|[->| ->]];reflexivity.
Qed.
Lemma immediate i : (i<8)%nat ->
 possible (code st (queue (StqFastTypePins.port i))) ->
 B (id (valid (StqFastTypePins.port i))) true ->
 B (id (out (pin i))) true.
Proof.
  intros I Op Valid.
  destruct (verified i I) as (Check & Eq & C & D1 & T1 & DA & E & D2 & T2 & DB & G & Any & W & A0 & A1 & A2 & Width & Invalid & Mux & Y & Out & Ac).
  destruct (StqFastTypePins.each i I) as (Q & V & _).
  pose proof (control _ _ Q C Op) as CSR.
  destruct (CsrPathIqOperandImmOp.links _ I) as [Q1 R1].
  rewrite <- Q1 in Op. pose proof (needed _ _ _ H I Op) as F. rewrite R1 in F.
  assert (EqA:accept (pin i)=valid (StqFastTypePins.port i)) by (do 8 (destruct i;[reflexivity|]);lia).
  rewrite <- EqA in Valid.
  assert (U:atwidth (root (bits (StqFastTypePins.port i))) 22).
  { destruct (bits (StqFastTypePins.port i));cbn [StqFastTypeTree.tree root] in V |- *;
    [|destruct V as (_ & _ & _ & V)|destruct V as [_ [_ V]]];exact (width_of _ _ _ V). }
  pose proof (GprPositiveBit.tap _ _ H _ _ 12 true U ltac:(lia) ltac:(lia) F) as O.
  pose proof (PhysicalPc.get d st H _ _ _ _ Y) as D.
  assert (B0:0<=1<2^1) by lia.
  exact (TrapLogic.band _ _ H _ _ _ _ _ true true Out (proj2 (LoadLogic.mux _ _ H _ _ _ 1 _ _ _ false _ 1 Mux
    ltac:(lia) CSR D (conj B0 O))) Valid).
Qed.
Lemma imm i : (i<8)%nat ->
 supported (code st (queue (StqFastTypePins.port i))) ->
 B (id (valid (StqFastTypePins.port i))) true -> B (id (out (pin i))) true.
Proof. intros I O. exact (immediate i I (or_introl O)). Qed.
End Circuit.
End PipelineImmediateFlag.
