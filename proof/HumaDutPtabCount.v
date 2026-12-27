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
From Huma Require Import HumaDutFrontCount.
Module PtabCount.
Local Notation step := FrontCount.step.
Definition size st:=word st 268346.
Definition clear st:=flag st 158743.
Definition take st:=(flag st 158759) && negb (clear st) && (negb (size st=?0) || flag st 158766).
Definition push st:=flag st 158766.
Definition count st:=((if clear st then 0 else size st)+Z.b2z (push st)-Z.b2z (take st)) mod 32.
Definition read_ptr st:=word st 268363.
Definition write_ptr st:=word st 268364.
Definition hd st:=if clear st then write_ptr st else (read_ptr st+Z.b2z (take st)) mod 16.
Definition tl st:=(write_ptr st+Z.b2z (push st)) mod 16.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation G := (good d st).
Lemma empty : B 172932 (size st=?0).
Proof.
 destruct (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto)) as [X A].
 apply (compute _ _ H 172932 1 15 84 (VExprUniOp VUniNot (node 268346)) _ ltac:(vm_compute;reflexivity)).
 unfold ev,RV.resize,RV.cast,node. cbn [evalExpr sfbits]. unfold rd in A. rewrite A.
 change (value 1 (Z.land ((Z.b2z ((word st 268346 mod 2^5) =? 0) mod 2) mod 2) 1)=value 1 (Z.b2z (word st 268346=?0))).
 rewrite (Z.mod_small _ _ X). destruct (word st 268346=?0);reflexivity.
Qed.
Lemma clearing : B 158743 (clear st).
Proof. exact (tap_bit _ _ H 158743 14 108 ltac:(vm_compute;auto)). Qed.
Lemma controls : B 172943 (take st) /\ B 172948 false.
Proof.
 pose proof (RobGrant.logical_not _ _ H 172945 57 326 158743 _ ltac:(vm_compute;reflexivity) clearing) as C.
 pose proof (RobGrant.logical_not _ _ H 172947 64 36 172932 _ ltac:(vm_compute;reflexivity) empty) as N.
 pose proof (CsrIrq.land _ _ H 172940 122 241 158759 172945 _ _ ltac:(vm_compute;reflexivity)
   (tap_bit _ _ H 158759 119 269 ltac:(vm_compute;auto)) C) as R.
 assert (D:B 172946 false).
 { apply (compute _ _ H 172946 1 96 140 (VExprBinOp VBinLAnd (RV.lit 1 0) (node 172945)) _ ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold PhysicalGuard.read in C.
   rewrite C. destruct (clear st);reflexivity. }
 split.
 - pose proof (CsrIrq.lor _ _ H 172942 110 130 172947 158766 _ _ ltac:(vm_compute;reflexivity)
     N (tap_bit _ _ H 158766 105 632 ltac:(vm_compute;auto))) as E.
   exact (CsrIrq.land _ _ H 172943 124 327 172940 172942 _ _ ltac:(vm_compute;reflexivity) R E).
 - exact (CsrIrq.land _ _ H 172948 105 634 172946 172947 _ _ ltac:(vm_compute;reflexivity) D N).
Qed.
Lemma outputs_ok : G 5 (node 172952) (count st) /\ G 4 (node 172956) (hd st) /\ G 4 (node 172954) (tl st).
Proof.
 destruct controls as [T D].
 pose proof (tap_bit _ _ H 158766 105 632 ltac:(vm_compute;auto)) as A.
 pose proof (PhysicalPc.get _ _ H 268364 4 871 1101 ltac:(vm_compute;auto)) as W.
 pose proof (PhysicalPc.get _ _ H 268363 4 871 1100 ltac:(vm_compute;auto)) as R.
 pose proof (PhysicalPc.get _ _ H 268346 5 871 1083 ltac:(vm_compute;auto)) as N.
 pose proof (mux _ _ H 172944 57 325 5 158743 (RV.lit 5 0) (node 268346) _ 0 _
   ltac:(vm_compute;reflexivity) ltac:(lia) clearing ltac:(split;[lia|reflexivity]) N) as C.
 pose proof (step d st H 5 172949 110 133 172944 172948 _ _ false ltac:(auto) ltac:(vm_compute;reflexivity) C D) as K.
 change (G 5 (node 172949) (((if clear st then 0 else size st)-0) mod 32)) in K.
 rewrite Z.sub_0_r,Z.mod_small in K by exact (proj1 C).
 pose proof (step d st H 5 172950 115 238 172949 158766 _ _ true ltac:(auto) ltac:(vm_compute;reflexivity) K A) as M.
 pose proof (step d st H 5 172952 129 861 172950 172943 _ _ false ltac:(auto) ltac:(vm_compute;reflexivity) M T) as U.
 change (G 5 (node 172952) (((((if clear st then 0 else size st)+Z.b2z (push st)) mod 32)-Z.b2z (take st)) mod 32)) in U.
 rewrite Zminus_mod_idemp_l in U.
 split;[exact U|]. split.
 - pose proof (step d st H 4 172955 129 862 268363 172943 _ _ true ltac:(auto) ltac:(vm_compute;reflexivity) R T) as S.
   exact (mux _ _ H 172956 131 147 4 158743 (node 268364) (node 172955) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) clearing W S).
 - pose proof (step d st H 4 172953 110 134 268364 172948 _ _ false ltac:(auto) ltac:(vm_compute;reflexivity) W D) as Q.
   change (G 4 (node 172953) ((write_ptr st-0) mod 16)) in Q.
   rewrite Z.sub_0_r,Z.mod_small in Q by exact (proj1 W).
   exact (step d st H 4 172954 115 239 172953 158766 _ _ true ltac:(auto) ltac:(vm_compute;reflexivity) Q A).
Qed.
End Net.
End PtabCount.
