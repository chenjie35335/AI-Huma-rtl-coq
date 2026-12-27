From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore.
Import Frame NativeStore.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutPc HumaDutEdge.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutPipelineEpochArray HumaDutLdOwnerUpdate HumaDutLdOwnerRead.
From Huma Require Import HumaDutPipelineEpochPins HumaDutExLoadMux.
Module PipelineEpochStep.
Import ReadZero LoadLogic PipelineEpochArray PipelineEpochPins.
Definition launch:=PipelineEpochPins.launch.
Lemma add d st a b c:observed d st -> atwidth a 4 -> atwidth b 1 -> drives c 4 (inc a b) ->
 word st (id c)=(word st (id a)+Z.b2z (flag st (id b))) mod 16.
Proof.
 intros H A B C.
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [X V].
 pose proof (tap_bit _ _ H _ _ _ B) as D.
 pose proof (join_value d st 3 1 (RV.lit 3 0) (op b) 0 _ ltac:(lia) ltac:(lia) eq_refl D) as Y.
 assert (E:ev d st (join 4 1 (RV.lit 3 0) (op b))=value 4 (Z.b2z (flag st (id b)))).
 { destruct (flag st (id b));exact Y. }
 apply (ExLoadMux.write _ _ H c 4 _ (width_of _ _ _ C)).
 apply (Frame.compute _ _ H _ _ _ _ _ _ C).
 unfold ev,RV.resize,RV.cast,inc. cbn [evalExpr]. unfold ev in E. rewrite E.
 unfold op,node. cbn [evalExpr]. unfold rd in V. rewrite V.
 set (x:=word st (id a)). set (y:=Z.b2z (flag st (id b))).
 change (Sret (HMapBits (szBAnd (szBAdd (Build_SZ x 4 false) (Build_SZ y 4 false))
  (Build_SZ (2^4-1) 4 false))) = value 4 ((x+y) mod 16)).
 assert (U:0<=y<2^4) by (unfold y;destruct (flag st (id b));cbn;lia).
 fold x in X.
 unfold szBAdd,szBin,szBAnd,szNorm,szNormZ. cbn [zof szof snof].
 rewrite !Z.max_id, (Z.mod_small _ _ X),(Z.mod_small _ _ U), !Z.mod_mod by lia.
 cbn [andb]. rewrite Z.mod_mod by lia.
 change (Sret (HMapBits (Build_SZ (Z.land ((x+y) mod 16) 15) 4 false))=value 4 ((x+y) mod 16)).
 change 15 with (Z.ones 4). rewrite Z.land_ones by lia. rewrite Z.mod_mod by lia. reflexivity.
Qed.
Theorem step init env s j q:DutTrace.legal init env s (S j) -> 0<=q<64 ->
 word (fst(s(S j))) (LdOwnerRead.ff q 3) =
 (word (fst(s j)) (LdOwnerRead.ff q 3) + Z.b2z (LdOwnerUpdate.allocated (fst(s j)) q) +
 Z.b2z (launch (fst(s j)) q)) mod 16.
Proof.
 intros L Q. destruct (DutEdge.at_edge _ _ _ _ L) as [d [H _]].
 destruct (verified q Q) as (A&B&C&D&E).
 rewrite (saved _ _ _ _ _ L Q),(value_at _ _ _ H Q),
  (add _ _ _ _ _ H (width_of _ _ _ D) C E),(add _ _ _ _ _ H A B D).
 rewrite Z.add_mod_idemp_l by lia. unfold dst. destruct (LdOwnerRead.ff q 3<?246510);reflexivity.
Qed.
End PipelineEpochStep.
