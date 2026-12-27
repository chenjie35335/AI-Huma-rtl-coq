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
From Huma Require Import HumaDutPtwNextLineHistory HumaDutPipelineVpnLayout HumaDutPipelineVpnSource HumaDutPipelineVpnRefill.
Module PipelineVpnWrite.
Import ArbBus PtwLine PtwLineArray StqWrite PtwLineWrite PipelineVpnLayout.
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
  (write st (Z.of_nat n)=true -> word st 262132=word st 271567) ->
  content (fst (snaps (S j))) n =
    if write st (Z.of_nat n) then word st 262132 else content st n.
Proof.
  intros L N st T. destruct (Stq.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H U]].
  fold st in H,U. assert (J:0<=PtwLine.pos n) by (unfold PtwLine.pos;lia).
  rewrite (edge _ _ _ _ _ L N). fold st.
  rewrite (bus_value d st H).
  destruct (write st (Z.of_nat n)) eqn:W.
  - apply (PtwPpn.equal _ _ 20 ltac:(lia)).
    + unfold cut. pose proof (bitSlice_bounds (pos n+29) (pos n+29+20) (data st)) as A. replace (pos n+29+20-(pos n+29)) with 20 in A by lia. exact A.
    + exact (proj1 (PhysicalPc.get _ _ H 262132 20 867 322 ltac:(vm_compute;auto))).
    + intros i I. rewrite WalkPhase.nested by lia.
      replace (pos n+29+i) with (pos n+(29+i)) by lia.
      rewrite (slice _ _ n (29+i) H N ltac:(lia)),W,(forward _ _ n (29+i) H N ltac:(lia)).
      pose proof (PipelineVpnSource.allow _ _ H U (T eq_refl) (29+i) ltac:(lia)) as Z.
      unfold PipelineVpnRefill.result in Z. replace (29+i-29) with i in Z by lia. exact Z.
  - rewrite <-(held _ _ _ H N).
    apply Z.bits_inj. intro i. unfold cut. rewrite !MatchDiagTrace.slice_bits by lia.
    destruct ((i <? 0) || (20 <=? i)) eqn:E;[reflexivity|].
    rewrite orb_false_iff,Z.ltb_ge,Z.leb_gt in E.
    pose proof (slice _ _ n (29+i) H N ltac:(lia)) as R. rewrite W in R.
    replace (i+(pos n+29)) with (pos n+(29+i)) by lia.
    rewrite <-!Reclaim.extract by lia. exact (f_equal (fun z=>z=?1) R).
Qed.
Import PtwLineHistory.
Lemma remembered start env snaps k q t :
  DutTrace.legal start env snaps k -> 0<=PtwCache.idx q<64 ->
  PtwRecent.last_write snaps k q t -> uninterrupted env k t ->
  word (fst(snaps t)) 262132=word (fst(snaps t)) 271567 ->
  content (fst (snaps k)) (Z.to_nat (PtwCache.idx q))=word (fst (snaps t)) 262132.
Proof.
  intros L I. induction k as [|k IH];intros (T & W & No) N D0;[lia|].
  assert (B:write (fst(snaps k)) (Z.of_nat (Z.to_nat (PtwCache.idx q)))=true -> word (fst(snaps k)) 262132=word (fst(snaps k)) 271567).
  { rewrite Z2Nat.id by lia. destruct (Nat.eq_dec k t) as [->|D];auto. destruct (PrfEdge.running _ _ _ _ L (N k ltac:(lia))) as (d & a & H & U & R & _). rewrite (sync _ _ _ H R),No by lia. discriminate. }
  rewrite (step _ _ _ _ (Z.to_nat (PtwCache.idx q)) L ltac:(lia) B),Z2Nat.id by lia.
  pose proof (DutEdge.previous _ _ _ _ L) as Lk.
  destruct (Nat.eq_dec k t) as [->|D];[now rewrite (written _ _ _ _ _ Lk W)|].
  destruct (PrfEdge.running _ _ _ _ L (N k ltac:(lia))) as (d & a & H & U & R & _).
  rewrite (sync _ _ _ H R),No by lia. apply (IH Lk).
  - split;[lia|]. split;[exact W|]. intros;apply No;lia.
  - intros m E. apply N. lia.
  - exact D0.
Qed.
End PipelineVpnWrite.

