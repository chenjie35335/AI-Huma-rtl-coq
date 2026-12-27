From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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

From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutReadZero.

Import ReadZero LoadLogic.
From Huma Require Import HumaDutPipelineEpochVector.
Module PipelineEpochLogic.
Import PipelineEpochVector.
Definition both (a b:nat->bool) i:=a i && b i.
Definition any (a:nat->bool):=a 14%nat || a 15%nat || a 16%nat || a 17%nat.
Definition val4 (a:nat->bool):=parts (parts (Z.b2z (a 17%nat)) (Z.b2z (a 16%nat)) 1 1)
 (parts (Z.b2z (a 15%nat)) (Z.b2z (a 14%nat)) 1 1) 2 2.
Lemma mask4 a b:negb (Z.land ((val4 a mod 16) mod 16) ((val4 b mod 16) mod 16) mod 16 =? 0)=any (both a b).
Proof.
 unfold val4,any,both. destruct (a 14%nat),(a 15%nat),(a 16%nat),(a 17%nat),
 (b 14%nat),(b 15%nat),(b 16%nat),(b 17%nat);reflexivity.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma packed g a:
 (forall i,(14<=i<18)%nat -> rd d st (id (g i))=value 1 (Z.b2z (a i))) ->
 ev d st (pack4 g)=value 4 (val4 a).
Proof.
 intro T. unfold pack4,val4. apply (join_value d st 2 2);try lia;
 apply (join_value d st 1 1);try lia;apply T;lia.
Qed.
Lemma reduce4 x y e f a b:
 drives x 4 (VExprBinOp VBinBAnd e f) -> drives y 1 (VExprUniOp VUniOr (op x)) ->
 ev d st e=value 4 (val4 a) -> ev d st f=value 4 (val4 b) ->
 rd d st (id y)=value 1 (Z.b2z (any (both a b))).
Proof.
 intros P Q A B. set (z:=Z.land ((val4 a mod 16) mod 16) ((val4 b mod 16) mod 16)).
 assert (T:rd d st (id x)=value 4 (z mod 16)).
 { apply (compute _ _ H _ _ _ _ _ _ P). unfold ev,RV.resize,RV.cast;cbn [evalExpr].
   unfold ev in A,B. rewrite A,B. change (value 4 (Z.land ((z mod 16) mod 16) (Z.ones 4))=value 4 (z mod 16)). rewrite Z.land_ones by lia. change (value 4 (z mod 16 mod 16 mod 16)=value 4 (z mod 16)). rewrite !Z.mod_mod by lia. reflexivity. }
 apply (compute _ _ H _ _ _ _ _ _ Q). unfold ev,op,node,RV.resize,RV.cast;cbn [evalExpr].
 unfold rd in T. rewrite T. rewrite <-mask4. fold z.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (z mod 16 mod 16 =? 0))))) =
  value 1 (Z.b2z (negb (z mod 16 =? 0)))).
 rewrite Z.mod_mod by lia. destruct (z mod 16 =?0);reflexivity.
Qed.
End Logic.
End PipelineEpochLogic.
