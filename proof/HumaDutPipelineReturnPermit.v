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
From Huma Require Import HumaDutModeNextLegal HumaDutFaultGate HumaDutFaultLegal.
Module PipelineReturnPermit.
Definition access old x := if x=?0x30200073 then ModePolicy.machine old=true else ModePolicy.denied old=false.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variable m:bool.
Hypothesis Code:word st 209152=ModeNextLegal.encoding m.
Lemma pin k n c : row_at cells 198 n=Some (eqn k (test (RV.lit 32 c) (node 209152))) ->
 0<=c<2^32 -> PhysicalGuard.read d st k (c=?ModeNextLegal.encoding m).
Proof.
 intros R B. rewrite <- Code. destruct (PhysicalPc.get d st H 209152 32 197 62 ltac:(vm_compute;auto)) as [C D].
 exact (SeqDecode.match32 d st H _ _ _ _ _ _ R D B C).
Qed.
Lemma code: PhysicalGuard.read d st 216342 false.
Proof.
 pose proof (FaultLegal.chain d st H FaultLegal.route FaultLegal.wired) as T.
 assert (Member:forall k,existsb (Z.eqb k) (FaultLegal.keys FaultLegal.route)=true ->
   In k (FaultLegal.keys FaultLegal.route)).
 { intros k W. apply existsb_exists in W as [x [I E]]. apply Z.eqb_eq in E. now subst x. }
 assert (Hit:existsb (flag st) (FaultLegal.keys FaultLegal.route)=true).
 { pose proof (pin 209472 120 807403635 ltac:(vm_compute;reflexivity) ltac:(lia)) as M.
   pose proof (pin 209487 121 270532723 ltac:(vm_compute;reflexivity) ltac:(lia)) as S0.
   apply existsb_exists. destruct m.
   - exists 209472. split;[apply Member;vm_compute;reflexivity|exact (ReadRoute.bit_value _ _ _ _ M)].
   - exists 209487. split;[apply Member;vm_compute;reflexivity|exact (ReadRoute.bit_value _ _ _ _ S0)]. }
 rewrite Hit in T. exact T.
Qed.
Lemma system : ModeNextLegal.denied st m=false ->
 word st 214139=0 /\ word st 214080=0 /\ word st 214000=0 /\ word st 224209=0 /\ word st 224069=0.
Proof.
 intro Perm. pose proof (ModeNextLegal.qualifiers d st H m Code) as R224016. rewrite Perm in R224016.
 pose proof code as R216342.
 assert (R209569:PhysicalGuard.read d st 209569 false).
 { pose proof (pin 209569 131 115 ltac:(vm_compute;reflexivity) ltac:(lia)) as V. destruct m;exact V. }
 assert (R209564:PhysicalGuard.read d st 209564 false).
 { pose proof (pin 209564 130 1048691 ltac:(vm_compute;reflexivity) ltac:(lia)) as V. destruct m;exact V. }
 pose proof (FaultGate.left _ _ H 214103 217 150 209569 214023 ltac:(vm_compute;reflexivity) 11 70 ltac:(vm_compute;auto) R209569) as R214103.
 pose proof (FaultGate.right _ _ H 214113 221 670 209125 214103 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R214103) as R214113.
 pose proof (FaultGate.right _ _ H 214123 246 104 104581 214113 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R214113) as R214123.
 pose proof (FaultGate.drop _ _ H 214139 247 369 208728 214123 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R214123) as R214139.
 pose proof (FaultGate.left _ _ H 214044 217 149 209569 214034 ltac:(vm_compute;reflexivity) 42 286 ltac:(vm_compute;auto) R209569) as R214044.
 pose proof (FaultGate.right _ _ H 214059 221 669 209125 214044 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R214044) as R214059.
 pose proof (FaultGate.right _ _ H 214069 246 103 104581 214059 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R214059) as R214069.
 pose proof (FaultGate.drop _ _ H 214080 247 368 208728 214069 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R214069) as R214080.
 pose proof (FaultGate.left _ _ H 213964 217 148 209569 213953 ltac:(vm_compute;reflexivity) 94 949 ltac:(vm_compute;auto) R209569) as R213964.
 pose proof (FaultGate.right _ _ H 213979 221 668 209125 213964 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R213964) as R213979.
 pose proof (FaultGate.right _ _ H 213989 246 102 104581 213979 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R213979) as R213989.
 pose proof (FaultGate.drop _ _ H 214000 247 367 208728 213989 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R213989) as R214000.
 pose proof (FaultGate.right _ _ H 224181 217 147 209125 209564 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R209564) as R224181.
 pose proof (FaultGate.right _ _ H 224197 221 667 104581 224181 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224181) as R224197.
 pose proof (FaultGate.drop _ _ H 224209 246 101 208728 224197 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224197) as R224209.
 pose proof (FaultGate.right _ _ H 216352 431 490 209125 216342 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R216342) as R216352.
 pose proof (FaultGate.right _ _ H 216363 433 654 104581 216352 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R216352) as R216363.
 pose proof (FaultGate.drop _ _ H 216371 436 942 208728 216363 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R216363) as R216371.
 pose proof (FaultGate.right _ _ H 224027 824 160 209125 224016 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R224016) as R224027.
 pose proof (gate_or _ _ H 224041 824 305 216371 224027 false false ltac:(vm_compute;reflexivity) R216371 R224027) as R224041.
 pose proof (FaultGate.right _ _ H 224056 824 450 104581 224041 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224041) as R224056.
 pose proof (FaultGate.drop _ _ H 224069 824 595 208728 224056 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224056) as R224069.
 repeat split.
 - exact (FaultGate.zero _ _ _ R214139).
 - exact (FaultGate.zero _ _ _ R214080).
 - exact (FaultGate.zero _ _ _ R214000).
 - exact (FaultGate.zero _ _ _ R224209).
 - exact (FaultGate.zero _ _ _ R224069).
Qed.
End Circuit.
Section Step.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis T:LdEnable.trap old=false.
Hypothesis K:x=0x30200073 \/ x=0x10200073.
Let A:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Let m:=x=?0x30200073.
Definition normal:=~PipelineIrqAdmits.missed old /\ PipelineFetchReport.accepts old i=true /\ access old x.
Lemma instruction: LoadDecode.accepted st=true -> word st 209152=ModeNextLegal.encoding m.
Proof.
 intro V. transitivity x;[exact (PipelineZicsrPermit.instruction _ _ _ _ L E N V)|].
 unfold m. destruct K as [->| ->];reflexivity.
Qed.
Lemma privilege : ModeNextLegal.denied st m=false <-> access old x.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (ModeTrace.captured _ _ _ _ L) as [M [_ Q]]. fold st old in M,Q.
 destruct (ModePolicy.privilege d st H) as [B C].
 unfold ModeNextLegal.denied,m,access. rewrite B,C,M,Q.
 destruct (x=?0x30200073);[rewrite negb_false_iff|];reflexivity.
Qed.
Theorem arbitration:CsrIrq.arbitration old st <-> normal.
Proof.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (orb_false_iff _ _) T) as [I S0].
 assert (IRQ:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) <-> ~PipelineIrqAdmits.missed old)
  by exact (iff_trans (IrqExact.presence_iff _ _ _ _ _ L E) (PipelineIrqAdmits.exact _)).
 assert (Z:CsrIrq.taken old=PhysicalEvent.raised (CsrIrq.cause st) -> word st 208728=0).
 { intro B. apply (LdStep.zero d st H 208728 160 14 ltac:(vm_compute;auto)).
   rewrite (LdStep.irq d st H A). exact (eq_trans (eq_sym B) I). }
 split.
 - intro B. destruct (CsrPathDenied.normal _ _ H old A B T) as [V G].
   refine (conj (proj1 IRQ (proj1 B)) (conj _ _)).
   + unfold old,i. rewrite <- (PipelineFetchReport.selected _ _ _ _ L).
     exact (PipelineTrapFence.fetch d st H V).
   + apply (proj1 privilege). rewrite <- (ReadRoute.bit_value _ _ _ _
       (ModeNextLegal.qualifiers d st H m (instruction V))). exact G.
 - intros (X&V&G). pose proof (proj2 IRQ X) as B. split;[exact B|]. intros _.
   unfold old,i in V. rewrite <- (PipelineFetchReport.selected _ _ _ _ L) in V.
   destruct (FaultFetch.clear d st H A (Z B) V) as (Acc&P&F).
   assert (Op:word st 209152 mod 128=115) by (rewrite (instruction Acc);destruct m;reflexivity).
   destruct (FenceFaultMemory.clear d st H ltac:(lia)) as (J&R&U&W).
   destruct (system d st H m (instruction Acc) (proj2 privilege G)) as (Y0&Y1&Y2&Y3&Y4).
   pose proof (FaultVector.clear d st H J R P Y0 Y1 Y2 U W Y3 Y4 F
      (FenceFaultBranch.clear d st H ltac:(lia))) as L0.
   unfold flag. rewrite L0,S0. reflexivity.
Qed.
End Step.
End PipelineReturnPermit.
