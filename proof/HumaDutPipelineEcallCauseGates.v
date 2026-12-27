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
Import LoadLogic.
From Huma Require Import HumaDutNpcFault.
From Huma Require Import HumaDutReadRoute HumaDutLdStep HumaDutNoWrite HumaDutRdLookup
 HumaDutGprPositiveLookup HumaDutLdClass HumaDutNpcFetch.
From Huma Require Import HumaDutFaultGate.
From Huma Require Import HumaDutCsrPathField HumaDutLoadHistory HumaDutFenceNextDenied HumaDutFenceNextDecode HumaDutFenceNextFetch.
From Huma Require Import HumaDutFaultLegal HumaDutFenceFaultArithmetic HumaDutFenceFaultSystem
 HumaDutFenceFaultMemory HumaDutFenceFaultBranch HumaDutFenceFaultEcall HumaDutPipelineFenceDecode
 HumaDutFaultVector HumaDutFaultFetch HumaDutLoadDecode HumaDutLoadFetch HumaDutSequential
 HumaDutCsrIrq HumaDutFence HumaDutModeNextLegal.
From Huma Require Import HumaDutSeqDecode HumaDutPipelineWfiGate.
From Huma Require Import HumaDutPtwNextHit HumaDutPtwNextRefFault HumaDutModeNextCause HumaDutPipelineEcallCauseValid.
Module PipelineEcallCauseGates.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Let m:=word st 232776.
Local Notation B:=(PhysicalGuard.read d st).
Lemma modes:B 214023 (m=?3) /\ B 214034 (m=?1) /\ B 213953 (m=?0).
Proof.
 pose proof (get _ _ H 232776 2 846 810 ltac:(vm_compute;auto)) as Q.
 pose proof (PtwHit.equal _ _ H 214023 11 70 2 (RV.lit 2 3) (node 232776) 3 _
  ltac:(vm_compute;reflexivity) ltac:(split;[lia|reflexivity]) Q) as M.
 pose proof (PtwHit.equal _ _ H 214029 11 71 2 (RV.lit 2 1) (node 232776) 1 _
  ltac:(vm_compute;reflexivity) ltac:(split;[lia|reflexivity]) Q) as S0.
 pose proof (proj1 (PtwRefFault.modes _ _ H)) as U.
 pose proof (gate_drop _ _ H 214034 42 286 214023 214029 _ _ ltac:(vm_compute;reflexivity) M S0) as S1.
 pose proof (gate_drop _ _ H 213939 42 285 214029 213928 _ _ ltac:(vm_compute;reflexivity) S0 U) as U1.
 pose proof (gate_drop _ _ H 213953 94 949 214023 213939 _ _ ltac:(vm_compute;reflexivity) M U1) as U2.
 fold m in M,S1,U2. assert (P:0<=m<4) by exact (proj1 Q).
 assert (m=0 \/ m=1 \/ m=2 \/ m=3) as [A|[A|[A|A]] ] by lia;
 rewrite A in M,S1,U2|-*;exact (conj M (conj S1 U2)).
Qed.
Hypothesis A:PhysicalGuard.active st.
Definition call:=LoadDecode.accepted st && (115=?word st 209152).
Lemma ports:flag st 214139=(call && (m=?3)) /\ flag st 214080=(call && (m=?1)) /\
 flag st 214000=(call && (m=?0)).
Proof.
 destruct modes as [M [S0 U]].
 pose proof (FenceDecode.step d st H) as P. pose proof (FenceDecode.skip d st H) as I.
 assert (Q:B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
 pose proof (PtwHit.equal _ _ H 209569 198 131 32 (RV.lit 32 115) (node 209152) 115 _
   ltac:(vm_compute;reflexivity) ltac:(split;[lia|reflexivity]) (get _ _ H 209152 32 197 62 ltac:(vm_compute;auto))) as G.
 pose proof (gate_and _ _ H 214103 217 150 209569 214023 _ _ ltac:(vm_compute;reflexivity) G M) as X214103.
 pose proof (gate_and _ _ H 214113 221 670 209125 214103 _ _ ltac:(vm_compute;reflexivity) P X214103) as X214113.
 pose proof (gate_and _ _ H 214123 246 104 104581 214113 _ _ ltac:(vm_compute;reflexivity) Q X214113) as X214123.
 pose proof (gate_drop _ _ H 214139 247 369 208728 214123 _ _ ltac:(vm_compute;reflexivity) I X214123) as X214139.
 pose proof (gate_and _ _ H 214044 217 149 209569 214034 _ _ ltac:(vm_compute;reflexivity) G S0) as X214044.
 pose proof (gate_and _ _ H 214059 221 669 209125 214044 _ _ ltac:(vm_compute;reflexivity) P X214044) as X214059.
 pose proof (gate_and _ _ H 214069 246 103 104581 214059 _ _ ltac:(vm_compute;reflexivity) Q X214059) as X214069.
 pose proof (gate_drop _ _ H 214080 247 368 208728 214069 _ _ ltac:(vm_compute;reflexivity) I X214069) as X214080.
 pose proof (gate_and _ _ H 213964 217 148 209569 213953 _ _ ltac:(vm_compute;reflexivity) G U) as X213964.
 pose proof (gate_and _ _ H 213979 221 668 209125 213964 _ _ ltac:(vm_compute;reflexivity) P X213964) as X213979.
 pose proof (gate_and _ _ H 213989 246 102 104581 213979 _ _ ltac:(vm_compute;reflexivity) Q X213979) as X213989.
 pose proof (gate_drop _ _ H 214000 247 367 208728 213989 _ _ ltac:(vm_compute;reflexivity) I X213989) as X214000.
 unfold call,LoadDecode.accepted.
 rewrite (ReadRoute.bit_value _ _ _ _ X214139),(ReadRoute.bit_value _ _ _ _ X214080),
   (ReadRoute.bit_value _ _ _ _ X214000). cbn [andb]. now rewrite !andb_assoc.
Qed.
End Circuit.
End PipelineEcallCauseGates.
