From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutArbBus HumaDutExLoadResponse.
From Huma Require Import HumaDutExLoadAgSelect HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutNpcDeepLdIqLsuPairs.

From Huma Require Import HumaDutPipelineWritePriority HumaDutPipelineWriteEvidence HumaDutPipelineWriteMixed HumaDutPipelineWriteLaunch.

From Huma Require Import HumaDutPipelineLoadGroup HumaDutPipelineWriteWinner
 HumaDutPipelineOverlap HumaDutPipelineWriteRows HumaDutPipelineWriteMux
 HumaDutPipelineWriteIndex HumaDutNpcDeepLdIqLsuHasData HumaDutExMulCapture
 HumaDutPipelineLoadRawBypass HumaDutPipelineLoadFallback HumaDutPipelineLoadSample
 HumaDutNpcBankCheck HumaDutNpcDeepLdEval HumaDutResultCheck HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdFlush HumaDutRobFlags.
Module PipelineLoadNoTakeWake.
Import NpcBankCheck PipelineLoadRawBypass.
Definition pins := [(L 129939 834 139)
;(L 130351 834 138)
;(L 130767 834 137)
;(L 131180 834 136)
;(L 131571 834 135)
;(L 131989 834 134)
;(L 132389 834 133)
;(L 132758 834 132)
;(L 133147 834 131)
;(L 133547 834 130)
;(L 133936 834 128)
;(L 134373 834 127)
;(L 134806 834 126)
;(L 135211 834 125)
;(L 135591 834 124)
;(L 135992 834 123)
;(L 136375 834 122)
;(L 136814 834 121)
;(L 137250 834 120)
;(L 137649 834 119)
;(L 138033 834 117)
;(L 138433 834 116)
;(L 138816 834 115)
;(L 139250 834 114)
;(L 139685 834 113)
;(L 140090 834 112)
;(L 140478 834 111)
;(L 140875 834 110)
;(L 141261 834 109)
;(L 141684 834 108)
;(L 142120 834 106)
;(L 142529 834 105)
;(L 142921 834 104)
;(L 143321 834 103)
;(L 143714 834 102)
;(L 144119 834 101)
;(L 144556 834 100)
;(L 144980 834 99)
;(L 145374 834 98)
;(L 145762 834 97)
;(L 146162 834 95)
;(L 146555 834 94)
;(L 146992 834 93)
;(L 147424 834 90)
;(L 147825 834 88)
;(L 148207 834 87)
;(L 148609 834 86)
;(L 148994 834 85)
;(L 149431 834 84)
;(L 149866 834 83)
;(L 150268 834 81)
;(L 150650 834 80)
;(L 151049 834 79)
;(L 151434 834 78)
;(L 151868 834 77)
;(L 152304 834 140)
;(L 152707 834 129)
;(L 153106 834 118)
;(L 153507 834 107)
;(L 153905 834 96)
;(L 154310 834 82)
;(L 154714 834 89)
;(L 155116 834 92)
;(L 155575 834 91)
].
Definition pin q:=nth (Z.to_nat q) pins (L 0 0 0).
Definition check f n:=let q:=Z.of_nat n in let r:=NpcDeepLdGate.route q in
 widthb f (pin q) 43 &&
 drive f (guard (rp (path_at q))) 1 (la (op (NpcDeepLdGate.wake r)) (tap_expr 1 (t (pin q) 43 32))).
Lemma cert:forallb (check (ResultCheck.cache mask)) (seq 0 64)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma idle d st q:observed d st -> 0<=q<64 ->
 flag st (id (NpcDeepLdGate.parked (NpcDeepLdGate.route q)))=false ->
 flag st (id (guard (rp (path_at q))))=false.
Proof.
 intros H Q P. pose proof (proj1 (forallb_forall _ _) cert (Z.to_nat q) ltac:(apply in_seq;lia)) as C.
 unfold check in C. rewrite Z2Nat.id in C by lia. cbv zeta in C. apply andb_true_iff in C as [X Y].
 destruct (NpcDeepLdGate.valid q Q) as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&W&_).
 pose proof (proj2 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))) as A.
 unfold NpcDeepLdFlush.waking in A. rewrite P in A.
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ (drive_ok _ _ _ _ Y)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ W)) (RobFlags.bit_at d st H (t (pin q) 43 32)
     ltac:(split;[exact (width_ok _ _ _ X)|cbn;lia])))), A. reflexivity.
Qed.
End PipelineLoadNoTakeWake.
