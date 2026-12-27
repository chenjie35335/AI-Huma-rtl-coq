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
From Huma Require Import HumaDutPtwNextLineHistory HumaDutPipelineVpnLevelLayout HumaDutPipelineVpnLevelSource HumaDutPipelineVpnLevel.
Module PipelineVpnLevelWrite.
Import ArbBus PtwLine PtwLineArray StqWrite PtwLineWrite PipelineVpnLevelLayout.
Lemma slice d st n i :
  observed d st -> (n<64)%nat -> 0<=i<60 ->
  cut (data st) (pos n+i) 1 =
    if write st (Z.of_nat n) then cut (val st fan) (pos n+i) 1 else cut (val st entries) (pos n+i) 1.
Proof.
  intros H Q I. destruct (PtwLineMask.shape _ _ H) as [T M].
  assert (W:0<=pos n /\ pos n+60<=3840) by (unfold pos;lia).
  unfold data,write. destruct (enabled st);[|reflexivity]. cbn [andb].
  assert (K:forall j,0<=j<1 -> Z.testbit (PtwLineMask.mask st) (j+(pos n+i))=(Z.of_nat n=?PtwLineMask.tail st)).
  { intros j J. rewrite M. replace (j+(pos n+i)) with (j+i+PtwLineMask.start (Z.of_nat n))
      by (unfold pos,PtwLineMask.start;lia). apply mask_bit;lia. }
  destruct (Z.of_nat n =? PtwLineMask.tail st) eqn:G;
    apply Z.bits_inj;intro j;unfold cut;rewrite !MatchDiagTrace.slice_bits by lia;
    destruct ((j <? 0) || (1 <=? j)) eqn:E;[reflexivity| |reflexivity|];
    rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E;unfold updated;
    rewrite Z.lor_spec,!Z.land_spec,MatchFtqEdge.invert_bit by lia;
    rewrite (K j ltac:(lia));cbn [andb orb negb];now rewrite ?orb_false_r.
Qed.
Theorem step start env snaps j n :
  DutTrace.legal start env snaps (S j) -> (n<64)%nat ->
  let st:=fst (snaps j) in
  content (fst (snaps (S j))) n =
    if write st (Z.of_nat n) then word st 271562 else content st n.
Proof.
  intros L N st. destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H U]].
  fold st in H,U. assert (J:0<=PtwLine.pos n) by (unfold PtwLine.pos;lia).
  rewrite (edge _ _ _ _ _ L N). fold st.
  rewrite (bus_value d st H).
  rewrite (slice _ _ n 49 H N ltac:(lia)).
  destruct (write st (Z.of_nat n));[|exact (held _ _ _ H N)].
  rewrite (forward _ _ n 49 H N ltac:(lia)).
  pose proof (PipelineVpnLevelSource.allow _ _ H U 49 eq_refl) as Z.
  unfold PipelineVpnLevel.result,PtwRefill.field_at in Z. rewrite Z. change (cut (word st 271562) 0 1=word st 271562).
  rewrite cut_zero by lia. apply Z.mod_small. exact (proj1 (PhysicalPc.get _ _ H 271562 1 874 310 ltac:(vm_compute;auto))).
Qed.
Import PtwLineHistory.
Lemma remembered start env snaps k q t :
  DutTrace.legal start env snaps k -> 0<=PtwCache.idx q<64 ->
  PtwRecent.last_write snaps k q t -> uninterrupted env k t ->
  content (fst (snaps k)) (Z.to_nat (PtwCache.idx q))=word (fst (snaps t)) 271562.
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
End PipelineVpnLevelWrite.

