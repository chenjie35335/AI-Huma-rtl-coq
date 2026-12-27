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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
Module FrontCount.
Definition size st:=word st 268327.
Definition clear st:=flag st 260323.
Definition take st:=MatchHold.ready st && negb (clear st) && negb (size st=?0).
Definition push st:=flag st 158771.
Definition count st:=((if clear st then 0 else size st)+Z.b2z (push st)-Z.b2z (take st)) mod 16.
Definition read_ptr st:=word st 268336.
Definition write_ptr st:=word st 268337.
Definition hd st:=if clear st then write_ptr st else (read_ptr st+Z.b2z (take st)) mod 8.
Definition tl st:=(write_ptr st+Z.b2z (push st)) mod 8.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma step w k p n a b x y (plus:bool) : ((w=3 \/ w=4) \/ w=5) ->
 row_at cells p n=Some (assignment k w (VExprBinOp (if plus then VBinAdd else VBinSub) (node a)
   (join w 1 (RV.lit (w-1) 0) (node b)))) ->
 G w (node a) x -> B b y ->
 G w (node k) ((if plus then x+Z.b2z y else x-Z.b2z y) mod 2^w).
Proof.
 intros W T [X A] Y. split;[apply Z.mod_pos_bound;destruct W as [[-> | ->] | ->];lia|].
 apply (compute _ _ H _ _ _ _ _ _ T).
 assert (V:ev d st (join w 1 (RV.lit (w-1) 0) (node b))=value w (Z.b2z y)).
 { unfold ev,join,RV.cast,node. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in Y.
   rewrite Y. destruct W as [[-> | ->] | ->];destruct y;reflexivity. }
 unfold ev,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite A,V.
 assert (C:0<=Z.b2z y<2^w) by (destruct W as [[-> | ->] | ->];destruct y;cbn;lia).
 destruct plus;destruct W as [[-> | ->] | ->];
 [change (value 3 (Z.land (((x mod 2^3 + Z.b2z y mod 2^3) mod 2^3) mod 2^3) (Z.ones 3))=value 3 ((x + Z.b2z y) mod 2^3))
 |change (value 4 (Z.land (((x mod 2^4 + Z.b2z y mod 2^4) mod 2^4) mod 2^4) (Z.ones 4))=value 4 ((x + Z.b2z y) mod 2^4))
 |change (value 5 (Z.land (((x mod 2^5 + Z.b2z y mod 2^5) mod 2^5) mod 2^5) (Z.ones 5))=value 5 ((x + Z.b2z y) mod 2^5))
 |change (value 3 (Z.land (((x mod 2^3 - Z.b2z y mod 2^3) mod 2^3) mod 2^3) (Z.ones 3))=value 3 ((x - Z.b2z y) mod 2^3))
 |change (value 4 (Z.land (((x mod 2^4 - Z.b2z y mod 2^4) mod 2^4) mod 2^4) (Z.ones 4))=value 4 ((x - Z.b2z y) mod 2^4))
 |change (value 5 (Z.land (((x mod 2^5 - Z.b2z y mod 2^5) mod 2^5) mod 2^5) (Z.ones 5))=value 5 ((x - Z.b2z y) mod 2^5))];
 rewrite Z.land_ones,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ C) by lia;reflexivity.
Qed.
Lemma empty : B 173303 (size st=?0).
Proof.
 destruct (PhysicalPc.get _ _ H 268327 4 871 1064 ltac:(vm_compute;auto)) as [X A].
 apply (compute _ _ H 173303 1 15 106 (VExprUniOp VUniNot (node 268327)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
 change (value 1 (Z.land ((Z.b2z ((word st 268327 mod 2^4) =? 0) mod 2) mod 2) 1)=value 1 (Z.b2z (word st 268327=?0))).
 rewrite (Z.mod_small _ _ X). destruct (word st 268327=?0);reflexivity.
Qed.
Lemma clearing : B 260323 (clear st).
Proof. exact (tap_bit _ _ H 260323 865 1264 ltac:(vm_compute;auto)). Qed.
Lemma controls : B 173309 (take st) /\ B 173314 false.
Proof.
 pose proof (RobGrant.logical_not _ _ H 173311 14 106 260323 _ ltac:(vm_compute;reflexivity) clearing) as C.
 pose proof (RobGrant.logical_not _ _ H 173313 64 56 173303 _ ltac:(vm_compute;reflexivity) empty) as N.
 pose proof (CsrIrq.land _ _ H 173308 96 132 158741 173311 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158741 57 316 ltac:(vm_compute;auto)) C) as R.
 assert (D:B 173312 false).
 { apply (compute _ _ H 173312 1 57 317 (VExprBinOp VBinLAnd (RV.lit 1 0) (node 173311)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in C.
   rewrite C. destruct (clear st);reflexivity. }
 split.
 - exact (CsrIrq.land _ _ H 173309 105 629 173308 173313 _ _ ltac:(vm_compute;reflexivity) R N).
 - exact (CsrIrq.land _ _ H 173314 102 65 173312 173313 _ _ ltac:(vm_compute;reflexivity) D N).
Qed.
Lemma outputs_ok : G 4 (node 173317) (count st) /\ G 3 (node 173321) (hd st) /\ G 3 (node 173319) (tl st).
Proof.
 destruct controls as [T D].
 pose proof (tap_bit _ _ H 158771 129 826 ltac:(vm_compute;auto)) as A.
 pose proof (PhysicalPc.get _ _ H 268337 3 871 1074 ltac:(vm_compute;auto)) as W.
 pose proof (PhysicalPc.get _ _ H 268336 3 871 1073 ltac:(vm_compute;auto)) as R.
 pose proof (PhysicalPc.get _ _ H 268327 4 871 1064 ltac:(vm_compute;auto)) as N.
 pose proof (mux _ _ H 173310 15 108 4 260323 (RV.lit 4 0) (node 268327) _ 0 _
   ltac:(vm_compute;reflexivity) ltac:(lia) clearing ltac:(split;[lia|reflexivity]) N) as C.
 pose proof (step 4 173315 106 168 173310 173314 _ _ false (or_introl (or_intror eq_refl)) ltac:(vm_compute;reflexivity) C D) as K.
 change (G 4 (node 173315) (((if clear st then 0 else size st)-0) mod 16)) in K.
 rewrite Z.sub_0_r,Z.mod_small in K by exact (proj1 C).
 pose proof (step 4 173316 131 135 173315 158771 _ _ true (or_introl (or_intror eq_refl)) ltac:(vm_compute;reflexivity) K A) as M.
 pose proof (step 4 173317 133 554 173316 173309 _ _ false (or_introl (or_intror eq_refl)) ltac:(vm_compute;reflexivity) M T) as U.
 change (G 4 (node 173317) (((((if clear st then 0 else size st)+Z.b2z (push st)) mod 16)-Z.b2z (take st)) mod 16)) in U.
 rewrite Zminus_mod_idemp_l in U.
 split;[exact U|]. split.
 - pose proof (step 3 173320 110 128 268336 173309 _ _ true (or_introl (or_introl eq_refl)) ltac:(vm_compute;reflexivity) R T) as S.
   exact (mux _ _ H 173321 115 236 3 260323 (node 268337) (node 173320) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) clearing W S).
 - pose proof (step 3 173318 106 169 268337 173314 _ _ false (or_introl (or_introl eq_refl)) ltac:(vm_compute;reflexivity) W D) as Q.
   change (G 3 (node 173318) ((write_ptr st-0) mod 8)) in Q.
   rewrite Z.sub_0_r,Z.mod_small in Q by exact (proj1 W).
   exact (step 3 173319 131 136 173318 158771 _ _ true (or_introl (or_introl eq_refl)) ltac:(vm_compute;reflexivity) Q A).
Qed.
End Net.
End FrontCount.
