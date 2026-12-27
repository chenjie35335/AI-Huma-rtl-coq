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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutFetchLine.

From Huma Require Import HumaDutSeqFetch HumaDutPclenShared HumaDutMatchSource
 HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutMatchFront HumaDutStq
 HumaDutNpcTrace HumaDutGprOrigin HumaDutGprOriginCert HumaDutGprCommit
 HumaDutGprSplit HumaDutGprTrace HumaDutNoWriteTrace HumaDutNoWrite HumaDutWb
 HumaDutGprAddr HumaDutGprData HumaDutRobFlags HumaDutRetire HumaDutCsrIrq
 HumaDutRobMask HumaDutReadTrace HumaDutStqProtocol HumaDutChecker HumaDutMatchReplay.

From Huma Require Import HumaDutSequential HumaDutGprPermit HumaDutGprOriginLink HumaDutGprOriginMatch.


From Huma Require Import HumaDutGrant HumaDutBankRead HumaDutCsrRead HumaDutLdEnable
 HumaDutModeNext HumaDutModeNextFlush HumaDutModeStep HumaDutTrapAgreement HumaDutTrapCases HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrSlots0 HumaDutCsr HumaDutModePolicy HumaDutCsrNormalMasks HumaDutCsrNormalFinal HumaDutCsrNormalInject HumaDutModeEvent HumaDutCsrAlias HumaDutBankRef HumaDutCsrReadonly HumaDutCsrSlots1 HumaDutCsrCommands HumaDutTransactions HumaDutCsrNormalMisaLink HumaDutCsrNormalPins HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4 HumaDutStoreRetirement HumaDutFenceNextEntry HumaDutFenceNextDenied HumaDutFence.
From Huma Require Import HumaDutFenceNextSlot HumaDutNormalBank HumaDutCsrPathExact HumaDutPipelineSeipPassive.
From Huma Require Import HumaDutPipelineFenceCsr HumaDutPipelineWidth HumaDutFenceNextControl
 HumaDutRobDoneGrant HumaDutRobDoneSpan HumaDutWbBase HumaDutSeip HumaDutStqFastTypeQNoA.
From Huma Require Import HumaDutPipelineFenceBank HumaDutPipelineWalk HumaDutFenceNextFetch
 HumaDutWalkNextMode HumaDutFrontRetired HumaDutFrontTranslation HumaDutRefinement
 HumaDutWalkTrace HumaDutFetchValid HumaDutPipelineStable.
From Huma Require Import HumaDutLdStep.
From Huma Require Import HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineZicsrPorts HumaDutPipelineZicsrAddress
 HumaDutPipelineZicsrNext HumaDutPipelineZicsrRead HumaDutPipelineFenceTop
 HumaDutCsrPathField HumaDutCsrPathRequest HumaDutPipelineSeipKnownBus
 HumaDutPipelineSeipSurvivor HumaDutPipelineTrapEvent HumaDutPipelineTrapFault
 HumaDutPipelineIrqAdmits HumaDutIrqExact HumaDutModeNextCause HumaDutFenceNextDenied.
From Huma Require Import HumaDutPipelineZicsrRegisters.
From Huma Require Import HumaDutPipelineZicsrGate HumaDutPipelineZicsrLegal
 HumaDutPipelineCsrEcall HumaDutCsrPathPermit HumaDutCsrPathAccess HumaDutCsrPathDenied
 HumaDutPipelineFetchReport HumaDutModeTrace HumaDutFaultFetch HumaDutFaultVector
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutPipelineZicsrTop.
From Huma Require Import HumaDutTrapLogic.
From Huma Require Import HumaDutPipelineTrapFence HumaDutFenceNextFetch
 HumaDutFenceNextDenied HumaDutPipelineZicsrPermit HumaDutPipelineFenceDecode.
From Huma Require Import HumaDutPipelineTrapDecision HumaDutPipelineTrapSimple HumaDutCsrNormalStep
 HumaDutStqFastTypeRetire HumaDutRobFlags.
From Huma Require Import HumaDutRobDonePhysical HumaDutPipelineKind HumaDutPipelineClass HumaDutNpcDeepVector HumaDutNpcDeepRaw
 HumaDutStqFastTypeQNoAVector HumaDutStqFastTypeQNoA HumaDutStqFastTypeTree HumaDutStqFastTypeGate
 HumaDutStqFastTypePins HumaDutStqFastTypeEval HumaDutStqFastTypeLink HumaDutStqWrite HumaDutReadZero
 HumaDutPipelineTrapDecoder HumaDutTrapPriority HumaDutTrapCases HumaDutRobDone HumaDutCsrPathCommit
 HumaDutPipelineTrapDetail HumaDutModeNextCause.
Module PipelineEcallExclude.
Lemma retain x y: Z.testbit (TrapPriority.masked x y) 1=true -> Z.testbit x 1=true.
Proof.
 unfold TrapPriority.masked,TrapPriority.clip,TrapPriority.sz,szBAnd,szNorm,szNormZ.
 cbn [zof szof snof]. rewrite !Z.max_id.
 rewrite Z.land_spec,!Z.mod_pow2_bits_low,Z.land_spec,!Z.mod_pow2_bits_low by lia.
 rewrite !andb_true_iff. tauto.
Qed.
Lemma low x y w n:1<n -> Z.testbit (parts x y w n) 1=true -> Z.testbit y 1=true.
Proof.
 intro N. unfold parts. rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. auto.
Qed.
Lemma istwo x:x=2 -> Z.testbit x 1=true.
Proof. intro E. rewrite E. reflexivity. Qed.
Local Opaque TrapPriority.masked.
Lemma cases k p a b c: TrapPriority.select k p a b c=2 -> k=9.
Proof.
 unfold TrapPriority.select,TrapPriority.first. intro E.
 pose proof (retain _ _ (retain _ _ (istwo _ E))) as B. unfold TrapPriority.candidates in B.
 apply low in B;[|lia]. apply low in B;[|lia]. apply low in B;[|lia].
 destruct (Z.eqb_spec k 9);[assumption|destruct b;discriminate].
Qed.
Definition property c ty (_:bool):=NpcDeepVector.legal c -> ty<>9.
Lemma raw d st i:observed d st -> (i<8)%nat ->
 let p:=StqFastTypePins.port i in let q:=StqFastTypeTree.queue p in
 property (StqFastTypeGate.code st q) (StqWrite.cut (word st (ReadZero.id (StqFastTypeTree.raw p))) 0 5)
 (StqFastTypeEval.accepts st q).
Proof.
 intros H I p q Op. destruct (StqFastTypeEval.accepts st q) eqn:A.
 - pose proof (PipelineClass.raw_branch _ _ _ H I Op A) as F. intro Y. assert (J:NpcDeepRaw.classify (StqFastTypeGate.code st q)=9) by exact (eq_trans (eq_sym F) Y). unfold NpcDeepRaw.classify in J.
   repeat destruct (_=?_);discriminate.
 - assert (B:StqFastTypeQNoAVector.other (StqFastTypeGate.code st q)).
   { unfold StqFastTypeQNoAVector.other. unfold NpcDeepVector.legal in Op. lia. }
   pose proof (StqFastTypeQNoA.other_raw _ _ _ H (StqFastTypePins.each i I) (StqFastTypeQNoAVector.pins i I) B) as V.
   intro Y. pose proof (eq_trans (eq_sym (proj2 V A)) Y) as Bad. discriminate.
Qed.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis S0:CsrIrq.synchronous old=true.
Hypothesis K:PipelineTrapSimple.ecall old.
Lemma selected : RobFlags.kind old i=9.
Proof.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (RobDone.event _ _ _ _ _ L E) as (_&_&_&_&_&A).
 assert (G:flag old 58453=true) by exact (proj1 (proj1 (andb_true_iff _ _) (proj1 (proj1 (andb_true_iff _ _) S0)))).
 destruct (A G) as [I _]. fold i in I. rewrite I.
 pose proof (proj1 K) as Y. rewrite (TrapPriority.encoded d old H) in Y.
 exact (cases _ _ _ _ _ Y).
Qed.
Lemma plain:~NpcDeepVector.legal (x mod 128).
Proof.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 assert (Z:PipelineKind.safe property 0 0 0) by (intros _;discriminate).
 pose proof (PipelineKind.row property raw Z _ _ _ _ (RobPhysical.index old i) P) as V.
 change (NpcDeepVector.legal (x mod 128) -> StqFastTypeLink.kind (GprOrigin.source s j i)<>9) in V.
 intro B. apply (V B). pose proof selected as R. pose proof (CsrPathCommit.positive _ _ _ _ L E) as Pos.
 pose proof (proj1 (Slots.on_trace _ _ _ _ L)) as I.
 unfold old in R. destruct j as [|k];[contradiction|].
 exact (eq_trans (eq_sym (PipelineTrapDecoder.kind _ _ _ _ i P I)) R).
Qed.
Lemma aligned:flag st 215646=false.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (C:~NpcDeepVector.legal (word st 209152 mod 128)).
 { destruct (LoadDecode.accepted st) eqn:B.
   - unfold st. rewrite (PipelineZicsrPermit.instruction _ _ _ _ L E N B). exact plain.
   - pose proof (LoadFetch.fetch _ _ _ _ L (proj2 (EdgeRetire.active_iff _ _ _ _ L) E)) as F.
     fold st in F. rewrite B in F. rewrite F. intros [X|[X|X]];discriminate. }
 unfold NpcDeepVector.legal in C. unfold flag.
 rewrite (FenceFaultBranch.clear d st H ltac:(fold st;tauto)). reflexivity.
Qed.
Theorem impossible:~PipelineTrapDecision.report env s j.
Proof.
 intros [[_ [_ D]] [_ [_ [Eq _]]]].
 fold old st in Eq,D. rewrite (proj2 (PipelineTrapSimple.zero old) K) in Eq.
 destruct D as [D|D];[apply D;symmetry;exact Eq|rewrite aligned in D;discriminate].
Qed.
End Step.
End PipelineEcallExclude.
