From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutGprOrigin HumaDutPipelineIllegalDecode HumaDutPipelineIllegalDispatch
 HumaDutStqFastTypeRetire HumaDutCsrPathRequest HumaDutPriority HumaDutLdEnable
 HumaDutGprOriginMatch HumaDutPipelineSeipKnownBus.
Module PipelineIllegalTrace.
Import GprOrigin PipelineIllegalDispatch.
Definition key n:=SqNextEntries.start (n mod 8) (n/8)+13.
Definition stored st n:=word st (key n).
Definition blocked z:=StqWrite.cut z 7 1.
Definition block:=forall start env snapshots j n,
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  let st:=fst(snapshots j) in let after:=fst(snapshots (S j)) in
  stored after n=0 -> (if flag st PhysicalGuard.running then
    if WbRobEdge.replaced st n then incoming st n else stored st n else 0)=0.
Section Run.
Hypothesis CAP:block.
Theorem history start env snapshots j n :
  DutTrace.legal start env snapshots (S j) -> (n<128)%nat ->
  stored (fst (snapshots (S j))) n=0 -> blocked (replay snapshots (S j) n)=0.
Proof.
  induction j as [|j IH];intros L N Z;pose proof (DutEdge.previous _ _ _ _ L) as Q;
    apply (CAP _ _ _ _ _ L N) in Z.
  - reflexivity.
  - cbv zeta in Z. rewrite (incoming_field _ _ _ _ _ Q N) in Z.
    cbn [replay]. destruct (flag (fst (snapshots (S j))) PhysicalGuard.running);[|reflexivity].
    destruct (WbRobEdge.replaced (fst (snapshots (S j))) n);[|exact (IH Q N Z)].
    unfold selected_value,packet_at in *. destruct (WbRobOrigin.choice (fst (snapshots (S j))) n);
      [exact Z|reflexivity].
Qed.
Theorem read start env snapshots j i :
  DutTrace.legal start env snapshots (S j) -> (i<8)%nat ->
  StqWrite.cut (word (fst (snapshots (S j))) (Dest.row i)) 12 1=0 ->
    blocked (source snapshots (S j) i)=0.
Proof.
  intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
  pose proof (RobCursor.on_trace _ _ _ _ L) as V.
  rewrite (RobPhysical.read _ _ _ H V I). unfold source.
  set (st := fst (snapshots (S j))). set (n:=RobPhysical.index st i).
  assert (N:(n<128)%nat) by exact (proj1 (RobPort.coordinates _ _ V I)).
  assert (A:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (B:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  intro Z. apply (history _ _ _ _ _ L N). change (word st (key n)=0). rewrite <- (SqNextFields.read d st H (n mod 8) (n/8) 12 (key n) 1 A B ltac:(reflexivity)).
  exact Z.
Qed.
Theorem clean start env snapshots j i :
 DutTrace.legal start env snapshots j -> (i<8)%nat ->
 RobFlags.exceptions (fst (snapshots j)) i = false ->
 StqWrite.cut (GprOrigin.source snapshots j i) 7 1=0.
Proof.
 destruct j as [|j];[reflexivity|].
 intros L I E. apply (read _ _ _ _ _ L I).
 unfold RobFlags.exceptions in E. rewrite !orb_false_iff in E.
 destruct E as [[_ P] _].
 set (x := word (fst (snapshots (S j))) (Dest.row i)).
 change ((StqWrite.cut x 12 1 =? 1) = false) in P.
 apply Z.eqb_neq in P. change (StqWrite.cut x 12 1 = 0). unfold StqWrite.cut,bitSlice in P |- *.
 change (Z.land (Z.shiftr x 12) (Z.ones 1) <> 1) in P.
 change (Z.land (Z.shiftr x 12) (Z.ones 1) = 0). rewrite Z.land_ones in P |- * by lia.
 change (Z.shiftr x 12 mod 2 <> 1) in P.
 change (Z.shiftr x 12 mod 2 = 0).
 pose proof (Z.mod_pos_bound (Z.shiftr x 12) 2 ltac:(lia)). lia.
Qed.
Theorem retired init env s j i : DutTrace.legal init env s (S j) ->
 Priority.event (env j) (env (S j)) (fst(s j)) i ->
 LdEnable.trap (fst(s j))=false ->
 let x:=GprOriginMatch.insn (source s j i) in
 CsrPathRequest.candidate x=true ->
 In (bitSlice x 20 32) PipelineSeipKnownBus.addresses.
Proof.
 intros L E T x K. destruct (RobPhysical.event _ _ _ _ _ L E) as [I _].
 exact (PipelineIllegalDecode.address _ _ _ _ _ L E T K
   (clean _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I (StqFastTypeRetire.clean _ _ _ _ _ L I E T))).
Qed.
End Run.
End PipelineIllegalTrace.
