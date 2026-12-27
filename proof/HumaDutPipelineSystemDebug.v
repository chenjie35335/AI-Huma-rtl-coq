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
From Huma Require Import HumaDutPipelineTrapFault HumaDutModeNextCause.
Module PipelineSystemDebug.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B:=(PhysicalGuard.read d st).
Lemma debug:flag st 224016=false -> word st 209152<>2065694835.
Proof.
 intros Y K.
 destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
 pose proof (SeqDecode.match32 _ _ H 209471 198 119 2065694835 (node 209152) _
      ltac:(vm_compute;reflexivity) X ltac:(lia) D) as U0. rewrite K in U0.
 pose proof (tap_bit _ _ H 223544 246 100 ltac:(vm_compute;auto)) as X0.
 pose proof (gate_or _ _ H 223583 247 366 209471 223544 true _ ltac:(vm_compute;reflexivity) U0 X0) as X223583.
 pose proof (SeqDecode.match32 _ _ H 209462 198 118 273678451 (node 209152) _
      ltac:(vm_compute;reflexivity) X ltac:(lia) D) as X209462. rewrite K in X209462.
 pose proof (ModeNextLegal.skip d st H 223587 251 344 209462 223569 223583 250 397 true
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209462 X223583) as R223587.
 pose proof (FenceDecode.sf_equal d st H) as U2.
 unfold FenceDecode.sf_hit in U2. rewrite FenceFetch.canonical,K in U2.
 pose proof (ModeNextLegal.skip d st H 223614 267 721 209449 223601 223587 266 179 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) U2 R223587) as X223614.
 assert (V:LoadLogic.decode st mod 2^32=115) by (rewrite LoadHistory.canonical,K;reflexivity).
  assert (X209438 : B 209438 false).
  { pose proof (decode_eq _ _ H 209438 198 116 4211 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223662 820 198 209438 223648 223614 820 47 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209438 X223614) as X223662.
  assert (X209427 : B 209427 false).
  { pose proof (decode_eq _ _ H 209427 198 115 8307 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223725 821 148 209427 223711 223662 821 63 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209427 X223662) as X223725.
  assert (X209426 : B 209426 false).
  { pose proof (decode_eq _ _ H 209426 198 114 12403 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223805 821 608 209426 223787 223725 821 498 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209426 X223725) as X223805.
  assert (X209413 : B 209413 false).
  { pose proof (decode_eq _ _ H 209413 198 113 20595 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223863 822 37 209413 223850 223805 821 939 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209413 X223805) as X223863.
  assert (X209404 : B 209404 false).
  { pose proof (decode_eq _ _ H 209404 198 112 24691 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 223932 823 198 209404 223919 223863 823 22 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209404 X223863) as X223932.
  assert (X209402 : B 209402 false).
  { pose proof (decode_eq _ _ H 209402 198 111 28787 ltac:(vm_compute;reflexivity) ltac:(lia)) as U.
    unfold hit in U. rewrite V in U. exact U. }
  pose proof (ModeNextLegal.skip d st H 224016 824 15 209402 224000 223932 823 902 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) X209402 X223932) as X224016.
  pose proof (ReadRoute.bit_value _ _ _ _ X224016) as F. rewrite Y in F. discriminate.
Qed.
Lemma breakpoint:PhysicalGuard.active st -> LoadDecode.accepted st=true -> word st 99521=0 -> word st 209152<>1048691.
Proof.
 intros A J N K.
 destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
 pose proof (SeqDecode.match32 _ _ H 209564 198 130 1048691 (node 209152) _
      ltac:(vm_compute;reflexivity) X ltac:(lia) D) as U0. rewrite K in U0.
 unfold LoadDecode.accepted in J. apply andb_true_iff in J as [I E]. apply negb_true_iff in I.
 pose proof (FenceDecode.step d st H) as P. rewrite E in P.
 pose proof (FenceDecode.skip d st H) as U. rewrite I in U.
 assert (Q:B 104581 true) by exact (read_at _ _ H 104581 1 105 113 1 ltac:(vm_compute;auto) (proj1 A)).
 pose proof (gate_and _ _ H 224181 217 147 209125 209564 true true ltac:(vm_compute;reflexivity) P U0) as D1.
 pose proof (gate_and _ _ H 224197 221 667 104581 224181 true true ltac:(vm_compute;reflexivity) Q D1) as D2.
 pose proof (gate_drop _ _ H 224209 246 101 208728 224197 false true ltac:(vm_compute;reflexivity) U D2) as D3.
 pose proof (proj1 (PipelineTrapFault.idle d st H N)) as F.
 unfold ModeNextCause.exception in F. rewrite (ReadRoute.bit_value _ _ _ _ D3) in F. discriminate.
Qed.
End Circuit.
End PipelineSystemDebug.
