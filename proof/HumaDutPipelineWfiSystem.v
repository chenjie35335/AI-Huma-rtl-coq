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
Module PipelineWfiSystem.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis K:word st 209152=0x10500073.
Local Notation B:=(PhysicalGuard.read d st).
Lemma full_miss k p n c :
 row_at cells p n = Some (eqn k (test (RV.lit 32 c) (node 209152))) ->
 0<=c<2^32 -> c<>0x10500073 -> B k false.
Proof.
 intros L W F.
 destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
 pose proof (SeqDecode.match32 _ _ H k p n c (node 209152) _ L X W D) as U.
 now rewrite K,(proj2 (Z.eqb_neq _ _) F) in U.
Qed.
Lemma system:word st 214139=0 /\ word st 214080=0 /\ word st 214000=0 /\ word st 224209=0 /\
 B 216371 false /\ B 224016 (PipelineWfiGate.denied (word st 232776) (word st 232778)).
Proof.
 pose proof (full_miss 209569 198 131 115 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209569.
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
 pose proof (full_miss 209564 198 130 1048691 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209564.
 pose proof (FaultGate.right _ _ H 224181 217 147 209125 209564 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R209564) as R224181.
 pose proof (FaultGate.right _ _ H 224197 221 667 104581 224181 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R224181) as R224197.
 pose proof (FaultGate.drop _ _ H 224209 246 101 208728 224197 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R224197) as R224209.
 assert (R209462:B 209462 true).
 { destruct (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)) as [D X].
   pose proof (SeqDecode.match32 _ _ H 209462 198 118 273678451 (node 209152) _
      ltac:(vm_compute;reflexivity) X ltac:(lia) D) as U.
   rewrite K in U. exact U. }
 pose proof (full_miss 209471 198 119 2065694835 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209471.
 pose proof (full_miss 209472 198 120 807403635 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209472.
 pose proof (full_miss 209487 198 121 270532723 ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;discriminate)) as R209487.
 pose proof (FaultGate.left _ _ H 223514 217 146 209487 73420 ltac:(vm_compute;reflexivity) 94 948 ltac:(vm_compute;auto) R209487) as R223514.
 pose proof (FaultGate.skip _ _ H 223544 246 100 209472 223532 223514 ltac:(vm_compute;reflexivity) 221 666 ltac:(vm_compute;auto) R209472 R223514) as R223544.
 pose proof (gate_or _ _ H 223583 247 366 209471 223544 false false ltac:(vm_compute;reflexivity) R209471 R223544) as R223583.
 pose proof (PipelineWfiGate.tw d st H) as P.
 pose proof (gate_or _ _ H 223569 250 397 223471 223583 _ false ltac:(vm_compute;reflexivity) P R223583) as R223569.
 pose proof (ReadRoute.logic_mux d st H 223587 251 344 209462 223569 223583 true _ false
    ltac:(vm_compute;reflexivity) R209462 R223569 R223583) as R223587.
 rewrite orb_false_r in R223587.
 pose proof (FenceDecode.sf_equal d st H) as U2.
 unfold FenceDecode.sf_hit in U2. rewrite FenceFetch.canonical,K in U2.
 pose proof (ModeNextLegal.skip d st H 223614 267 721 209449 223601 223587 266 179 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) U2 R223587) as X223614.
 assert (R216342:PhysicalGuard.read d st 216342 false).
 { pose proof (FaultLegal.chain d st H FaultLegal.route FaultLegal.wired) as T.
   assert (Hit:existsb (flag st) (FaultLegal.keys FaultLegal.route)=true).
   { apply existsb_exists. exists 209462. split.
     - assert (Member:forall k,existsb (Z.eqb k) (FaultLegal.keys FaultLegal.route)=true ->
           In k (FaultLegal.keys FaultLegal.route)).
       { intros k W. apply existsb_exists in W as [x [I E]]. apply Z.eqb_eq in E. now subst x. }
       apply Member;vm_compute;reflexivity.
     - exact (ReadRoute.bit_value _ _ _ _ R209462). }
   rewrite Hit in T. exact T. }
 pose proof (FaultGate.right _ _ H 216352 431 490 209125 216342 ltac:(vm_compute;reflexivity) 191 81 ltac:(vm_compute;auto) R216342) as R216352.
 pose proof (FaultGate.right _ _ H 216363 433 654 104581 216352 ltac:(vm_compute;reflexivity) 105 113 ltac:(vm_compute;auto) R216352) as R216363.
 pose proof (FaultGate.drop _ _ H 216371 436 942 208728 216363 ltac:(vm_compute;reflexivity) 160 14 ltac:(vm_compute;auto) R216363) as R216371.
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
  exact (conj (FaultGate.zero _ _ _ R214139) (conj (FaultGate.zero _ _ _ R214080)
   (conj (FaultGate.zero _ _ _ R214000) (conj (FaultGate.zero _ _ _ R224209) (conj R216371 X224016))))).
Qed.
End Circuit.
End PipelineWfiSystem.
