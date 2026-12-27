From Coq Require Import List ZArith Bool Lia PrimString.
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

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
Module PtwTranslated.
Import ArbBus PtwThreshold PtwPayload.
Definition request := Cat (Wire 1 (Tap 271562 1 None 874 310))
  (Cat (Wire 20 (Tap 271561 20 None 874 309)) (Wire 8 (Tap 271564 8 None 874 312))).
Definition carried st src :=
  PtwPpn.page st=saved src true Page /\ level st=(saved src true Level=?1) /\
  bitSlice (payload st) 0 8=saved src true Perm.
Lemma direct d st : observed d st -> flag st 160006=true -> carried st st.
Proof.
  intros H Y. pose proof (tap_bit _ _ H 160006 156 334 ltac:(vm_compute;auto)) as A. rewrite Y in A.
  assert (B:valid request) by (vm_compute;repeat constructor;discriminate).
  pose proof (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 160008 406 679 29 160006
    (expr request) (node 159992) true (val st request) (word st 159992)
    ltac:(vm_compute;reflexivity) ltac:(lia) A (evaluate _ _ _ H B)
    (PhysicalPc.get _ _ H 159992 29 403 381 ltac:(vm_compute;auto)))) as P.
  change (payload st=val st request) in P.
  unfold carried,PtwPpn.page,level. rewrite P.
  split;[|split].
  - exact (ArbBus.slice d st request 8 20 (Some (Tap 271561 20 None 874 309))
      H B ltac:(lia) ltac:(lia) ltac:(change (8+20<=29);lia) ltac:(reflexivity)).
  - apply (f_equal (fun x=>x=?1)).
    exact (ArbBus.slice d st request 28 1 (Some (Tap 271562 1 None 874 310))
      H B ltac:(lia) ltac:(lia) ltac:(change (28+1<=29);lia) ltac:(reflexivity)).
  - exact (ArbBus.slice d st request 0 8 (Some (Tap 271564 8 None 874 312))
      H B ltac:(lia) ltac:(lia) ltac:(change (0+8<=29);lia) ltac:(reflexivity)).
Qed.
Lemma shape z r v a : PtwAligned.consistent z r v ->
  PtwPpn.compose (bitSlice (PtwResult.final_pte z) 10 30) (PtwResult.upper z) a=
  PtwPage.translate (bitSlice z 65 97) (bitSlice z 0 32) a.
Proof.
  intros (_ & _ & Z0 & _).
  change (bitSlice z 64 65=Z.b2z (HumaWalkChecker.dut_descend (bitSlice z 65 97))) in Z0.
  unfold PtwResult.final_pte,PtwResult.upper,PtwPage.translate. rewrite Z0.
  destruct (HumaWalkChecker.dut_descend _);[reflexivity|].
  change (parts (StqWrite.cut (StqWrite.cut (bitSlice z 65 97) 10 20) 10 10)
       (bitSlice a 12 22) 10 10=parts (bitSlice (bitSlice z 65 97) 20 30) (bitSlice a 12 22) 10 10).
  rewrite WalkPhase.nested by lia. reflexivity.
Qed.
Theorem translated d st start env snaps j :
  observed d st -> routed d st -> PtwSelect.valid st ->
  DutTrace.legal start env snaps (S j) -> let src:=fst (snaps (S j)) in
  PtwValid.ready src (PtwKeep.cust true)=true -> carried st src ->
  (flag st 160122=false -> saved src true Fault=0) ->
  PtwLookupRecords.translated st (PtwAligned.packet src true).
Proof.
  intros H U V L src R [A [B _]] F N. specialize (F N).
  rewrite (PtwPpn.formula _ _ H U V),A,B.
  pose proof (PtwResult.response_spec _ _ _ _ true L R) as Q. fold src in Q.
  destruct Q as [[_ [G _]]|(_ & _ & P & _ & T)];[lia|].
  rewrite P,T. assert (K:forall b:bool, (Z.b2z b=?1)=b) by (intros [];reflexivity). rewrite K.
  exact (shape _ _ _ _ (PtwAligned.aligned _ _ _ _ true L R)).
Qed.
End PtwTranslated.
