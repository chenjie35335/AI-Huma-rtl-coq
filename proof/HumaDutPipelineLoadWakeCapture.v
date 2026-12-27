From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutPipelineLoadWordBank HumaDutNpcBankCheck HumaDutReadZero
 HumaDutLoadCore HumaDutNpcDeepLdWires HumaDutNpcDeepLdEligible.
From Huma Require Import HumaDutPipelineLoadWordPins HumaDutPipelineWriteDc HumaDutExLoadResponse
 HumaDutPc.
From Huma Require Import HumaDutPipelineLoadWordMux HumaDutPipelineLoadFallback
 HumaDutPipelineLoadSample HumaDutPipelineLoadRawBypass HumaDutReadRoute
 HumaDutResultCheck HumaDutSelect.
From Huma Require Import HumaDutPipelineLoadTake HumaDutNpcDeepLdGate HumaDutNpcDeepLdFlush
 HumaDutReclaim HumaDutRobFlags.
Module PipelineLoadWakeCapture.
Import Bus LoadLogic ReadZero NpcBankCheck PipelineLoadRawBypass.
Definition ew_pin q:=nth (Z.to_nat q) [
L 129939 834 139;
L 130351 834 138;
L 130767 834 137;
L 131180 834 136;
L 131571 834 135;
L 131989 834 134;
L 132389 834 133;
L 132758 834 132;
L 133147 834 131;
L 133547 834 130;
L 133936 834 128;
L 134373 834 127;
L 134806 834 126;
L 135211 834 125;
L 135591 834 124;
L 135992 834 123;
L 136375 834 122;
L 136814 834 121;
L 137250 834 120;
L 137649 834 119;
L 138033 834 117;
L 138433 834 116;
L 138816 834 115;
L 139250 834 114;
L 139685 834 113;
L 140090 834 112;
L 140478 834 111;
L 140875 834 110;
L 141261 834 109;
L 141684 834 108;
L 142120 834 106;
L 142529 834 105;
L 142921 834 104;
L 143321 834 103;
L 143714 834 102;
L 144119 834 101;
L 144556 834 100;
L 144980 834 99;
L 145374 834 98;
L 145762 834 97;
L 146162 834 95;
L 146555 834 94;
L 146992 834 93;
L 147424 834 90;
L 147825 834 88;
L 148207 834 87;
L 148609 834 86;
L 148994 834 85;
L 149431 834 84;
L 149866 834 83;
L 150268 834 81;
L 150650 834 80;
L 151049 834 79;
L 151434 834 78;
L 151868 834 77;
L 152304 834 140;
L 152707 834 129;
L 153106 834 118;
L 153507 834 107;
L 153905 834 96;
L 154310 834 82;
L 154714 834 89;
L 155116 834 92;
L 155575 834 91] (L 0 0 0).
Definition pages:=[834]%nat.
Definition ew q:=nth (Z.to_nat q) [129939; 130351; 130767; 131180; 131571; 131989; 132389; 132758; 133147; 133547; 133936; 134373; 134806; 135211; 135591; 135992; 136375; 136814; 137250; 137649; 138033; 138433; 138816; 139250; 139685; 140090; 140478; 140875; 141261; 141684; 142120; 142529; 142921; 143321; 143714; 144119; 144556; 144980; 145374; 145762; 146162; 146555; 146992; 147424; 147825; 148207; 148609; 148994; 149431; 149866; 150268; 150650; 151049; 151434; 151868; 152304; 152707; 153106; 153507; 153905; 154310; 154714; 155116; 155575] 0.
Definition lookup:=ResultCheck.cache (map (fun n=>existsb (Nat.eqb n) pages) (seq 0 857)).
Definition test n:=let q:=Z.of_nat n in
 (id (ew_pin q)=?ew q) && widthb lookup (ew_pin q) 43 &&
 drive lookup (guard (rp (path_at q))) 1
  (la (op (NpcDeepLdGate.wake (NpcDeepLdGate.route q))) (tap_expr 1 (t (ew_pin q) 43 32))).
Lemma cert:forallb test (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma take d st q:observed d st -> 0<=q<64 -> NpcDeepLdFlush.waking st q=true ->
 Z.testbit (word st (ew q)) 32=true -> PipelineLoadSample.taking st q=true.
Proof.
 intros H Q W X.
 pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat q) ltac:(apply in_seq;lia)) as A.
 unfold test in A. rewrite Z2Nat.id in A by lia. cbv zeta in A.
 rewrite !andb_true_iff,Z.eqb_eq in A. destruct A as [[E B] D].
 destruct (NpcDeepLdGate.valid _ Q) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&K&_).
 unfold lookup in B,D.
 pose proof (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ D)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ K))
   (RobFlags.bit_at _ _ H (t (ew_pin q) 43 32)
      ltac:(split;[exact (width_ok _ _ _ B)|cbn [t offset size];lia]))) as T.
 destruct (PipelineLoadSample.taking st q) eqn:F;[reflexivity|].
 pose proof (proj2 (proj2 (PipelineLoadTake.inactive _ _ _ H Q F))) as Y.
 rewrite (ReadRoute.bit_value _ _ _ _ T) in Y. unfold NpcDeepLdFlush.waking in W.
 rewrite W in Y. change (true && (bitSlice (word st (id (ew_pin q))) 32 (32+1)=?1)=false) in Y.
 rewrite E,Reclaim.extract,X in Y by lia. discriminate.
Qed.
End PipelineLoadWakeCapture.
