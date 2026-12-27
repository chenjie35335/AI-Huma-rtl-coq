From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutCapture HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextLine.
From Huma Require Import HumaDutPtwNextLineCheck.
From Huma Require Import HumaDutPtwNextLineCheck0 HumaDutPtwNextLineCheck1 HumaDutPtwNextLineCheck2
  HumaDutPtwNextLineCheck3 HumaDutPtwNextLineRead HumaDutPtwNextOneHot HumaDutPtwNextLayout
  HumaDutPtwNextRows HumaDutPtwNextCache HumaDutPtwNextThreshold HumaDutPtwNextTranslated HumaDutCsrIrq.
From Huma Require Import HumaDutPtwNextLineHit HumaDutPtwNextLineArray HumaDutStqWrite
  HumaDutWalkNextBarePhase HumaDutPtwNextLineMask.
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutPtwNextLineLayout HumaDutPtwNextLineSource HumaDutPtwNextLineRefill
  HumaDutPtwNextWrite HumaDutPtwNextArray HumaDutPtwNextMask HumaDutPtwNextRecent HumaDutPtwNextPpn
  HumaDutMatchDiagTrace HumaDutMatchFtqEdge HumaDutPrfEdge HumaDutStq HumaDutPtwNextRefill.
From Huma Require Import HumaDutWalkNextBareTrace HumaDutPtwNextLineWrite HumaDutPtwNextOneHot HumaDutPtwNextPayload
  HumaDutPtwNextCanonical HumaDutPtwNextIwalk HumaDutInput HumaDutRetire.
Module PtwLineHistory.
Import PtwLineWrite PtwLineRead.
Lemma sync d st q : observed d st -> rd d st 2=value 1 1 ->
  write st (PtwCache.idx q)=PtwWrite.write st q.
Proof.
  intros H R. unfold write,PtwWrite.write,PtwArray.enabled.
  pose proof (CsrIrq.land _ _ H 177142 400 33 2 159325 true _ ltac:(vm_compute;reflexivity)
    R (tap_bit _ _ H 159325 393 174 ltac:(vm_compute;auto))) as X.
  rewrite (ReadRoute.bit_value _ _ _ _ X). reflexivity.
Qed.
Lemma written start env snaps t q : DutTrace.legal start env snaps t ->
  PtwWrite.write (fst (snaps t)) q=true -> write (fst (snaps t)) (PtwCache.idx q)=true.
Proof.
  intros L W. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [K Q]]].
  destruct (Q _ _ _ Retire.reset_row) as [v [X V]].
  change (0<=v<2) in X. change (sfind 2 (env t)=value 1 v) in V.
  pose proof (K _ _ _ Retire.reset_row) as E.
  change (rd d (fst (snaps t)) 2=sfind 2 (env t)) in E. rewrite V in E.
  assert (v=0 \/ v=1) as [->| ->] by lia;[|rewrite (sync _ _ _ H E);exact W].
  pose proof (CsrIrq.land _ _ H 177142 400 33 2 159325 false _ ltac:(vm_compute;reflexivity)
    E (tap_bit _ _ H 159325 393 174 ltac:(vm_compute;auto))) as D.
  unfold PtwWrite.write,PtwArray.enabled in W. rewrite (ReadRoute.bit_value _ _ _ _ D) in W. discriminate.
Qed.
Definition uninterrupted (env:nat->State) k t :=
  forall m,(t<m<k)%nat -> DutTrace.signal (env m) reset_n_id 1 1.
Lemma remembered start env snaps k q t :
  DutTrace.legal start env snaps k -> 0<=PtwCache.idx q<64 ->
  PtwRecent.last_write snaps k q t -> uninterrupted env k t ->
  content (fst (snaps k)) (Z.to_nat (PtwCache.idx q))=PtwLineRefill.response (fst (snaps t)).
Proof.
  intros L I. induction k as [|k IH];intros (T & W & No) N;[lia|].
  rewrite (step _ _ _ _ (Z.to_nat (PtwCache.idx q)) L ltac:(lia)),Z2Nat.id by lia.
  pose proof (DutEdge.previous _ _ _ _ L) as Lk.
  destruct (Nat.eq_dec k t) as [->|D];[now rewrite (written _ _ _ _ _ Lk W)|].
  destruct (PrfEdge.running _ _ _ _ L (N k ltac:(lia))) as (d & a & H & U & R & _).
  rewrite (sync _ _ _ H R),No by lia. apply (IH Lk).
  - split;[lia|]. split;[exact W|]. intros;apply No;lia.
  - intros m E. apply N. lia.
Qed.
Lemma link d src st : observed d src ->
  PtwThreshold.payload st=PtwLineRefill.response src -> PtwTranslated.carried st src.
Proof.
  intros H P. unfold PtwTranslated.carried,PtwPpn.page,PtwThreshold.level. rewrite P.
  assert (B:ArbBus.valid PtwTranslated.request) by (vm_compute;repeat constructor;discriminate).
  split;[|split].
  - exact (ArbBus.slice d src PtwTranslated.request 8 20 (Some (Tap 271561 20 None 874 309))
      H B ltac:(lia) ltac:(lia) ltac:(change (8+20<=29);lia) ltac:(reflexivity)).
  - apply (f_equal (fun x=>x=?1)).
    exact (ArbBus.slice d src PtwTranslated.request 28 1 (Some (Tap 271562 1 None 874 310))
      H B ltac:(lia) ltac:(lia) ltac:(change (28+1<=29);lia) ltac:(reflexivity)).
  - exact (ArbBus.slice d src PtwTranslated.request 0 8 (Some (Tap 271564 8 None 874 312))
      H B ltac:(lia) ltac:(lia) ltac:(change (0+8<=29);lia) ltac:(reflexivity)).
Qed.
Theorem source start env snaps k q t :
  DutTrace.legal start env snaps k ->
  PtwRecent.cached snaps k q t -> uninterrupted env k t ->
  PtwIwalk.source snaps k t.
Proof.
  intros L C N. right. split;[exists q;exact C|].
  destruct C as (_ & X & Q & W). destruct (Frame.at_edge _ _ _ _ L) as [d H].
  split;[exact (proj1 (PtwOneHot.selected _ _ _ H Q))|].
  pose proof (proj1 (PtwLayout.member _ (PtwLayout.selected_in _ _ _ Q))) as I.
  destruct (Frame.at_edge _ _ _ _ (WalkOrigin.prefix _ _ _ _ t L ltac:(destruct W;lia))) as [a A].
  exact (link _ _ _ A (eq_trans (PtwLineHit.hit _ _ _ H X Q) (remembered _ _ _ _ _ _ L I W N))).
Qed.
End PtwLineHistory.
