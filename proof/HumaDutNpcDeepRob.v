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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprOpPins HumaDutGprLastImmPins HumaDutStqFastTypeFlow.
From Huma Require Import HumaDutGprOpFlow HumaDutNpcDeepDecode HumaDutNpcDeepPins.
From Huma Require Import HumaDutNpcDeepVector HumaDutNpcDeepInverse HumaDutNpcDeepRaw
  HumaDutNpcDeepFlow HumaDutStqFastTypeTree HumaDutStqFastTypePins HumaDutStqFastTypeGate
  HumaDutStqFastTypeAlu HumaDutStqFastTypeLink HumaDutGprOriginMatch HumaDutNpcDeepFormats
  HumaDutNpcNextDirect HumaDutNpcNextIndirect HumaDutMatchRoutes HumaDutLoadHistory.
From Huma Require Import HumaDutNpcDeepBundle HumaDutGprOriginLink HumaDutSqNextReplay
  HumaDutNpc HumaDutNpcDeepQueue HumaDutMatchRobPath HumaDutRetire HumaDutNpcNextField
  HumaDutNpcNextImm HumaDutSeqFetch.
Module NpcDeepRob.
Import NpcDeepBundle MatchExtract.
Definition packet (s:nat->IFF) j i := GprOrigin.source s j i.
Theorem decoded start env s j i :
  DutTrace.legal start env s (S j) -> (i<8)%nat ->
  let old:=fst (s j) in let x:=NpcDeepQueue.decoded env s j i in let z:=packet s j i in
  Priority.event (env j) (env (S j)) old i -> Npc.ctl old i=true ->
  x=GprOriginMatch.insn z /\ Npc.ty old i=StqFastTypeLink.kind z /\
  NpcDeepVector.legal (x mod 128) /\ Npc.ty old i=NpcDeepRaw.classify (x mod 128) /\
  cut z 58 32=immediate x /\ (x mod 128=99 -> cut z 97 3=LoadHistory.funct3 x).
Proof.
  intros L I old x z E C. pose proof (DutEdge.previous _ _ _ _ L) as P.
  destruct j as [|j].
  - destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & F & _).
    discriminate (Retire.unique _ _ _ _ _ R F).
  - pose proof (proj1 (SqNextReplay.event _ _ _ _ _ L E)) as T.
    rewrite (StqFastTypeLink.selected _ _ _ _ _ P I) in T.
    change (Npc.ty old i=StqFastTypeLink.kind z) in T.
    change (NpcDeepInverse.branch (Npc.ty old i) = true) in C. rewrite T in C.
    assert (NZ:z<>0) by (intro Y;rewrite Y in C;discriminate).
    pose proof (GprOriginLink.same_packet _ _ _ _ _ P I NZ) as R.
    rewrite (MatchRobPath.exact_word _ _ _ _ _ P) in R.
    change (x=GprOriginMatch.insn z) in R.
    refine (conj R (conj T _)). rewrite T,R.
    exact (row _ _ _ _ (RobPhysical.index old i) P C).
Qed.
Definition valid ty x := (ty=4 -> LoadHistory.funct3 x<>2 /\ LoadHistory.funct3 x<>3) /\
                         (ty=2 -> LoadHistory.funct3 x=0).
Definition classified ty x :=
  (ty =? 4) = NpcNextField.br x /\ (ty =? 2) = NpcNextField.jalr x /\
  (ty =? 1) = NpcNextField.jal x /\ NpcNextImm.immediate x = immediate x.
Lemma classify ty x : NpcDeepVector.legal (x mod 128) -> ty=NpcDeepRaw.classify (x mod 128) ->
  valid ty x -> classified ty x.
Proof.
  intros K -> [A B].
  assert (D:LoadHistory.opcode x=x mod 128) by
    (unfold LoadHistory.opcode;rewrite bitSlice_alt by lia;unfold bitSlice';rewrite Z.pow_0_r,Z.div_1_r;reflexivity).
  assert (F:0<=LoadHistory.funct3 x<8) by (exact (bitSlice_bounds 12 15 x)).
  unfold classified,NpcNextImm.immediate,immediate,NpcNextField.br,NpcNextField.jalr,NpcNextField.jal,LoadHistory.key.
  rewrite D. generalize dependent (LoadHistory.funct3 x).
  destruct K as [K|[K|K]];rewrite K;intros f A B F.
  - specialize (A eq_refl). assert (f=0 \/ f=1 \/ f=4 \/ f=5 \/ f=6 \/ f=7) by lia.
    destruct H as [->|[->|[->|[->|[->| ->]]]]];repeat split;reflexivity.
  - rewrite (B eq_refl);repeat split;reflexivity.
  - assert (f=0 \/ f=1 \/ f=2 \/ f=3 \/ f=4 \/ f=5 \/ f=6 \/ f=7) by lia.
    destruct H as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]];repeat split;reflexivity.
Qed.
End NpcDeepRob.
