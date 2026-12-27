From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutStqFastTypeQBDMask HumaDutNpcDeepStaTlbRsRow HumaDutLoadCore.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutWbBase HumaDutNpcDeepStaTlbBusyPins.
Import Bus NpcDeepStaTlbBusyPins.
From Huma Require Import HumaDutStore HumaDutPack HumaDutNpcDeepStaTlbBusyEdge.
Import NpcDeepStaTlbBusyEdge NativeStore.
Module NpcDeepStaTlbBusyBus.
Definition awakened st t := Z.testbit (word st 14319) t.
Definition tag st i:=word st (id (addr i)).
Lemma width i : (i<64)%nat -> atwidth (addr i) 7.
Proof.
 intros I. destruct (NpcDeepStaTlbRsRow.capture true _ I) as [_ [_ [_ T]]].
 unfold atwidth,located,addr. cbn [key Bus.page Bus.index] in T. unfold NpcDeepStaTlbRsRow.cell in T. rewrite T. split;reflexivity.
Qed.
Lemma select d st i : observed d st -> (i<64)%nat ->
 picked st i=awakened st (tag st i).
Proof.
 intros H I.
 pose proof (proj1 (forallb_forall _ _) cert _ (proj2 (in_seq 64 0 i) ltac:(lia))) as T.
 unfold check in T. cbv zeta in T. rewrite !andb_true_iff in T.
 destruct T as [[_ W] _].
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width _ I)) as [A X].
 destruct (PhysicalPc.get _ _ H 14319 128 524 436 ltac:(vm_compute;auto)) as [B Y].
 set (n:=tag st i). set (u:=word st 14319).
 assert (R:rd d st (id (wake (line i))) = value 1 ((Z.shiftr u n) mod 2^1)).
 { apply (compute _ _ H _ _ _ _ _ _ (StqFastTypeQBDMask.drives_ok _ _ _ _ W)).
   unfold ev,RV.resize,RV.cast,access,op,node. cbn [evalExpr sfbits].
   unfold rd in X,Y. rewrite X,Y. fold n u.
   change (Sret (HMapBits (szBAnd
     (szCastV (Build_SZ 1 32 false)
        (Build_SZ (Z.shiftr (u mod 2^128) (((n mod 2^7) * 1) mod 2^32)) 128 false))
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u n) mod 2^1)).
   change (0<=n<2^7) in A. rewrite (Z.mod_small u (2^128) B),(Z.mod_small n (2^7) A),Z.mul_1_r,
      (Z.mod_small n (2^32) ltac:(lia)).
   change (Sret (HMapBits (szBAnd (Build_SZ ((Z.shiftr u n) mod 2^1) 1 false)
     (Build_SZ (2^1-1) 1 false))) = value 1 ((Z.shiftr u n) mod 2^1)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold picked,flag. unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ R).
 unfold awakened. fold u n. change (((Z.shiftr u n) mod 2^1 =? 1)=Z.testbit u n).
 assert (E:0<=n) by exact (proj1 A).
 change ((((Z.shiftr u n) mod 2)=?1)=Z.testbit u n).
 rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l by lia. destruct (Z.testbit u n);reflexivity.
Qed.
End NpcDeepStaTlbBusyBus.

