From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
From Huma Require Import HumaDutCsrPathIqHit HumaDutStqFastTypeQBValid HumaDutLoadAddress HumaDutSelect HumaDutPack.
Import Select Pack.
Module CsrPathIqLimitProd.
Import StqFastTypeQBValid StqFastTypeQBFireRoute.
Definition dest i:=node (GprPermitFlow.dec i).
Definition bus:=join 7 4 (join 3 2 (dest 6%nat) (join 2 1 (dest 5%nat) (dest 4%nat)))
 (join 4 2 (join 2 1 (dest 3%nat) (dest 2%nat)) (join 2 1 (dest 1%nat) (dest 0%nat))).
Definition mask:=tap_expr 7 (Tap 256533 8 (Some 0) 863 451).
Definition producer st i:=Z.testbit (word st 169648) (Z.of_nat i).
Lemma circuit:drives (L 169648 15 80) 7 (VExprBinOp VBinBAnd mask bus).
Proof. vm_compute;reflexivity. Qed.
Definition wires st :=
 let x i:=word st (GprPermitFlow.dec i) in
 parts (parts (x 6%nat) (parts (x 5%nat) (x 4%nat) 1 1) 1 2)
 (parts (parts (x 3%nat) (x 2%nat) 1 1) (parts (x 1%nat) (x 0%nat) 1 1) 2 2) 3 4.
Lemma below x y w n j:0<=j<n -> Z.testbit (parts x y w n) j=Z.testbit y j.
Proof.
 intro J. unfold parts. rewrite Z.lor_spec,Z.shiftl_spec_low,Z.mod_pow2_bits_low by lia. reflexivity.
Qed.
Lemma above x y w n j:n<=j<w+n -> 0<=n -> Z.testbit (parts x y w n) j=Z.testbit x (j-n).
Proof.
 intros J N. unfold parts. rewrite Z.lor_spec,Z.shiftl_spec_high,Z.mod_pow2_bits_low,
 Z.mod_pow2_bits_high,Bool.orb_false_r by lia. reflexivity.
Qed.
Lemma select_bit st i:(i<7)%nat -> Z.testbit (wires st) (Z.of_nat i)=Z.testbit (word st (GprPermitFlow.dec i)) 0.
Proof.
 intro B. unfold wires. do 7 (destruct i;[repeat first [rewrite below by lia|rewrite above by lia];reflexivity|]);lia.
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma allowed:word st 169648=Z.land (bitSlice (word st 256533) 0 7) (wires st).
Proof.
 assert (M:good d st 7 mask (bitSlice (word st 256533) 0 7)).
 { apply (good_tap d st H 7 (Tap 256533 8 (Some 0) 863 451));[lia|split;[vm_compute;auto|cbn [offset size];lia]]. }
 assert (D:forall i,(i<7)%nat -> good d st 1 (dest i) (word st (GprPermitFlow.dec i))).
 { intros i I. exact (PhysicalPc.get d st H _ _ _ _ (proj1 (CsrPathFreeReq.network i ltac:(lia)))). }
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (D 1%nat ltac:(lia)) (D O ltac:(lia))) as A.
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (D 3%nat ltac:(lia)) (D 2%nat ltac:(lia))) as B.
 pose proof (LoadAddress.combine d st 1 1 _ _ _ _ ltac:(lia) ltac:(lia) (D 5%nat ltac:(lia)) (D 4%nat ltac:(lia))) as C.
 pose proof (LoadAddress.combine d st 1 2 _ _ _ _ ltac:(lia) ltac:(lia) (D 6%nat ltac:(lia)) C) as U.
 pose proof (LoadAddress.combine d st 2 2 _ _ _ _ ltac:(lia) ltac:(lia) B A) as V.
 assert (W:good d st 7 bus (wires st)) by exact (LoadAddress.combine d st 3 4 _ _ _ _ ltac:(lia) ltac:(lia) U V).
 destruct M as [X J]. destruct W as [Y K].
 set (x:=bitSlice (word st 256533) 0 7) in *. set (y:=wires st) in *.
 assert (Q:Z.land x y mod 2^7=Z.land x y).
 { rewrite <- Z.land_ones,<- Z.land_assoc,Z.land_ones by lia. rewrite (Z.mod_small y _ Y). reflexivity. }
 assert (E:rd d st 169648=value 7 (Z.land x y)).
 { apply (compute _ _ H _ _ _ _ _ _ circuit).
   apply Pack.resize_same;[lia|rewrite <- Q;apply Z.mod_pos_bound;lia|].
   unfold ev. cbn [evalExpr]. fold (ev d st). rewrite J,K.
   change (value 7 (Z.land ((x mod 2^7) mod 2^7) ((y mod 2^7) mod 2^7)) = value 7 (Z.land x y)).
   now rewrite !(Z.mod_small _ _ X),!(Z.mod_small _ _ Y). }
 rewrite Frame.read_eq in E by exact (proj1 (Frame.lookup _ _ H _ _ _ circuit)).
 unfold word at 1. rewrite E. reflexivity.
Qed.
Lemma hit i r:(i<7)%nat -> SpecMap.hit st r i=true -> producer st i=true.
Proof.
 intros I E. destruct (CsrPathIqHit.launch _ _ i r H ltac:(lia) E) as (P&Q&_).
 apply andb_prop in P as [P _]. apply andb_prop in P as [P _].
 change (StqWrite.cut (word st (GprPermitFlow.dec i)) 0 1=1) in Q.
 rewrite StqWrite.cut_zero,Z.mod_small in Q by (first [lia|exact (proj1 (PhysicalPc.get d st H _ _ _ _ (proj1 (CsrPathFreeReq.network i ltac:(lia)))) )]).
 unfold producer. rewrite allowed,Z.land_spec,select_bit,Q by lia.
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r,Z.mod_pow2_bits_low by lia. rewrite andb_true_r. exact P.
Qed.
End Net.
End CsrPathIqLimitProd.
