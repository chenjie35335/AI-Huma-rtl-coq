From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData.
From Huma Require Import HumaDutNpcDeepLdIqLsuValid HumaDutRobFlags.
From Huma Require Import HumaDutNpcDeepLdIqLsuStage.
From Huma Require Import HumaDutReclaim.
Module NpcDeepLdIqLsuPairs.
Import NpcDeepLdIqLsuHasData NpcDeepLdIqLsuValid NpcDeepLdIqLsuStage.
Definition valid st i:=flag st (id (act (line i))).
Definition address st i:=word st (id (held (line1 i))).
Definition index st i:=pick st 6 (entry (line1 i)).
Definition duplicate st i:=exists l,(14<=l<18)%nat /\ l<>i /\ valid st l=true /\ address st l=address st i.
Definition drive r:=drives (extra r) 1 (VExprBinOp VBinShr (node 94450)
  (VExprBinOp VBinMul (tap_expr 6 (entry r)) (RV.num 1))).
Lemma checked1 i:(14<=i<18)%nat -> drive (line1 i).
Proof. intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate. Qed.
Lemma shift d st i:observed d st -> (14<=i<18)%nat ->
 flag st (id (extra (line1 i)))=Z.testbit (word st 94450) (index st i).
Proof.
 intros H I. pose proof (checked1 _ I) as D.
 destruct (verified _ I) as [[_ [_ [W _]]] _]. change (proper 6 (entry (line1 i))) in W.
 destruct (good_tap _ _ H 6 _ ltac:(lia) W) as [T F].
 destruct (PhysicalPc.get _ _ H 94450 64 295 211 ltac:(vm_compute;auto)) as [B E].
 set (z:=word st 94450) in *. set (q:=pick st 6 (entry (line1 i))) in *.
 assert (P:rd d st (id (extra (line1 i)))=value 1 (Z.shiftr z q mod 2^1)).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in F. rewrite F.
   unfold node. cbn [evalExpr]. unfold rd in E. rewrite E.
   change (Sret (HMapBits (szBAnd (Build_SZ (Z.shiftr (z mod 2^64) (((q mod 2^6)*1) mod 2^32) mod 2^1) 1 false)
    (Build_SZ (2^1-1) 1 false))) = value 1 (Z.shiftr z q mod 2^1)).
   rewrite (Z.mod_small _ _ T),(Z.mod_small _ _ B),Z.mul_1_r,(Z.mod_small q (2^32) ltac:(lia)).
   rewrite Pack.mask by (try lia;apply Z.mod_pos_bound;lia). reflexivity. }
 unfold flag,index. fold q. rewrite (ExLoadMux.write d st H _ _ _ (width_of _ _ _ D) P).
 rewrite <-Reclaim.extract by lia. rewrite bitSlice_alt by lia. unfold bitSlice'. replace (q+1-q) with 1 by lia. now rewrite Z.shiftr_div_pow2 by lia.
Qed.
Lemma live init env s j i : DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 let st:=fst(s j) in
 valid (fst(s(S j))) i=((pick st 1 (v (line1 i))=?1) && Z.testbit (word st 94450) (index st i)).
Proof.
 intros L I st. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (verified i I) as (_&_&_&_&V&_&A&_&_&D&_).
 pose proof (logical _ _ H _ _ _ _ _ D (RobFlags.bit_at _ _ H _ V) (tap_bit _ _ H _ _ _ A)) as X.
 unfold valid. rewrite (proj2 (proj2 (registers _ _ _ _ _ L I))),(ReadRoute.bit_value _ _ _ _ X),
   (shift _ _ _ H I). reflexivity.
Qed.
Lemma transfer init env s j i l:
 DutTrace.legal init env s (S j) -> (14<=i<18)%nat -> (14<=l<18)%nat -> l<>i ->
 valid (fst(s(S j))) i=true -> index (fst(s j)) l=index (fst(s j)) i ->
 flag (fst(s j)) (id (need (line1 l)))=true -> duplicate (fst(s(S j))) i.
Proof.
 intros L I U D A Eq Y.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct (verified l U) as (_&_&_&_&V&B&_&_&_&_&C&_).
 pose proof (logical _ _ H _ _ _ _ _ C (RobFlags.bit_at _ _ H _ V) (RobFlags.bit_at _ _ H _ B)) as X.
 rewrite (ReadRoute.bit_value _ _ _ _ X) in Y.
 exists l. split;[exact U|]. split;[exact D|]. split.
 - rewrite (live _ _ _ _ _ L U),Eq,(proj1 (andb_prop _ _ Y)). rewrite (live _ _ _ _ _ L I) in A.
   exact (proj2 (andb_prop _ _ A)).
 - unfold address. rewrite (proj1 (registers _ _ _ _ _ L U)),(proj1 (registers _ _ _ _ _ L I)). exact Eq.
Qed.
Theorem active d st i:observed d st -> (14<=i<18)%nat ->
 flag st (selected i)=true -> valid st i=true.
Proof. intros H I E. destruct (checked i I) as [W U]. exact (all d st _ H W (eq_trans (f_equal (flag st) U) E)). Qed.
End NpcDeepLdIqLsuPairs.
