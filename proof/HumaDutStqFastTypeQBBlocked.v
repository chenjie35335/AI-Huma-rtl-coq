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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore
  HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneBase HumaDutRobDoneOccupancy
  HumaDutRobDoneCapacity HumaDutRobDoneRoom HumaDutRobDoneTally
  HumaDutResetDispatch HumaDutResetRename HumaDutRobDoneLaunch.
From Huma Require Import HumaDutReadZero HumaDutExLoadAgCheck HumaDutNpcNextCache HumaDutStq.
From Huma Require Import HumaDutPack HumaDutExLoadMaskCore HumaDutCsrIrq HumaDutReadRoute HumaDutRobDoneHead
 HumaDutRobDoneOffers HumaDutRobDoneEnqueue HumaDutRobDoneSpan HumaDutResetOffers HumaDutMatchDecodeBus
 HumaDutStateNextSource HumaDutWbRobEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextOnce.
From Huma Require Import HumaDutReclaim HumaDutStateNextUnique.
From Huma Require Import HumaDutStqFastTypeQBValid HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBOrigin HumaDutMatchPipeEdge HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBSiblings HumaDutRobDoneOffers HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBSpan HumaDutPc HumaDutStateNextOnehot HumaDutStateNextBalance HumaDutMatchFtqLogic HumaDutSelect HumaDutPack.
Module StqFastTypeQBBlocked.
Import Frame LoadLogic NativeStore ReadZero Bus Select Pack.
Definition blocked st i:=Z.testbit (word st 176929) (Z.of_nat i).
Definition failmask x := 255-((Z.land x ((256-x) mod 256)-1) mod 256).
Definition down x:=forallb (fun i=>Z.testbit x (Z.of_nat i) ||
 forallb (fun j=>negb (Z.testbit x (Z.of_nat j))) (seq 0 (S i))) (seq 0 8).
Lemma masks:forallb (fun n=>down (failmask (Z.of_nat n))) (seq 0 256)=true.
Proof. vm_compute;reflexivity. Qed.
Lemma mask_order x : 0<=x<256 -> down (failmask x)=true.
Proof.
 intro X. pose proof (proj1 (forallb_forall _ _) masks (Z.to_nat x)
   ltac:(apply in_seq;lia)) as E. cbv beta in E. now rewrite Z2Nat.id in E by lia.
Qed.
Section Circuit.
Context {d st} (H:observed d st).
Lemma invert8 a x k p n : row_at cells p n=Some (assignment k 8 (VExprUniOp VUniNeg (RV.resize 8 a))) ->
 good d st 8 a x -> good d st 8 (node k) (255-x).
Proof.
 intros T [B Q]. change (0<=x<256) in B. split;[change (0<=255-x<256);lia|].
 apply (compute _ _ H _ _ _ _ _ _ T). apply resize_same;[lia|change (0<=255-x<256);lia|].
 pose proof (resize_same d st 8 _ _ ltac:(lia) B Q) as V.
 unfold ev in *. cbn [evalExpr]. now rewrite V.
Qed.
Lemma prefix : down (word st 176929)=true.
Proof.
 pose proof (PhysicalPc.get d st H 176859 8 507 206 ltac:(vm_compute;auto)) as G.
 set (x:=word st 176859) in *. change (good d st 8 (node 176859) x) in G.
 pose proof (proj1 G) as B. change (0<=x<256) in B.
 pose proof (invert8 _ _ 176875 509 124 ltac:(vm_compute;reflexivity) G) as [C I].
 assert (A:good d st 8 (node 176879) ((256-x) mod 256)).
 { split;[apply Z.mod_pos_bound;lia|].
   assert (Inc:row_at cells 511 163=Some (assignment 176879 8 (VExprBinOp VBinAdd (node 176875) (RV.lit 8 1)))) by (vm_compute;reflexivity).
   apply (compute _ _ H _ _ _ _ _ _ Inc). unfold ev,RV.resize,RV.cast,node in I|-*.
   cbn [evalExpr sfbits] in I|-*. rewrite I.
   change (value 8 (Z.land (((255-x) mod 256 + 1) mod 256 mod 256) 255) = value 8 ((256-x) mod 256)).
   rewrite (Z.mod_small (255-x) 256 ltac:(lia)),Zmod_mod.
   replace (255-x+1) with (256-x) by lia. change 255 with (Z.ones 8).
   rewrite Z.land_ones by lia. change (2^8) with 256. now rewrite Zmod_mod. }
 pose proof (StateNextOnehot.band d st H (L 176883 513 236) _ _ _ _ ltac:(vm_compute;reflexivity) G A) as W.
 pose proof (PhysicalPc.get d st H 176883 8 513 236 ltac:(vm_compute;auto)) as Y.
 change (good d st 8 (node 176883) (word st (id (L 176883 513 236)))) in Y. rewrite W in Y.
 pose proof (StateNextBalance.subtract d st H _ (RV.lit 8 1) _ 1 176919 517 341 ltac:(vm_compute;reflexivity) Y
    (conj (A:=0<=1<2^8) ltac:(lia) eq_refl)) as D.
 pose proof (invert8 _ _ 176921 519 160 ltac:(vm_compute;reflexivity) D) as V.
 pose proof (LoadLogic.mux d st H 176929 521 278 8 176889 _ (RV.lit 8 0) _ _ 0 ltac:(vm_compute;reflexivity)
   ltac:(lia) (tap_bit d st H 176889 509 125 ltac:(vm_compute;auto)) V (conj (A:=0<=0<2^8) ltac:(lia) eq_refl)) as M.
 rewrite (MatchFtqBus.same _ _ _ _ _ M). destruct (flag st 176889);[exact (mask_order _ B)|reflexivity].
Qed.
Lemma earlier b i : (b<=i<8)%nat -> blocked st i=false -> blocked st b=false.
Proof.
 intros I V. pose proof (proj1 (forallb_forall _ _) prefix i ltac:(apply in_seq;lia)) as A.
 cbv beta in A. unfold blocked in V. rewrite V,orb_false_l in A.
 apply negb_true_iff. exact (proj1 (forallb_forall _ _) A b ltac:(apply in_seq;lia)).
Qed.
End Circuit.
End StqFastTypeQBBlocked.
