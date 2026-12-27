From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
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

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutGuard HumaDutExLoadMux HumaDutReadRoute HumaDutPack.

Import HumaNative.
Module NpcDeepStaTlbMux.
Definition ext l:=input_at (id l) (ReadZero.page l) (idx l).
Definition bypassed w l f a b:=
 drives l w (VExprCond (op f) (op a) (op b)) /\ ext a.
Definition reject w l f a:=drives l w (VExprCond (op f) (RV.lit w 0) (op a)).
Section Circuit.
Variables d st:State.
Hypotheses (H:observed d st) (R:routed d st).
Lemma pass w l f a b:0<w -> bypassed w l f a b -> atwidth f 1 -> atwidth b w ->
 flag st (id f)=false -> word st (id l)=word st (id b).
Proof.
 intros W [D A] F B X. destruct (R _ _ _ A) as [u V].
 pose proof (tap_bit _ _ H _ _ _ F) as T. rewrite X in T.
 destruct (PhysicalPc.get _ _ H _ _ _ _ B) as [P Q].
 apply (ExLoadMux.write d st H _ _ _ (width_of _ _ _ D)).
 apply (Frame.compute _ _ H _ _ _ _ _ _ D). apply Pack.resize_same;[exact W|exact P|].
 unfold ev,op,node. cbn [evalExpr]. unfold PhysicalGuard.read,rd in T. unfold rd in V. unfold ev,rd in Q.
 rewrite T,V,Q. reflexivity.
Qed.
Lemma zero w l f a:0<w -> reject w l f a -> atwidth f 1 -> atwidth a w ->
 flag st (id f)=false -> word st (id l)=word st (id a).
Proof.
 intros W D F A X.
 rewrite (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ 0 _ W D (tap_bit _ _ H _ _ _ F)
   ltac:(split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ A)),X. reflexivity.
Qed.
Lemma low k h l:
 drives k 1 (VExprBinOp VBinEq (join 2 1 (op h) (op l)) (RV.lit 2 1)) ->
 atwidth h 1 -> atwidth l 1 -> flag st (id k)=true -> flag st (id l)=true.
Proof.
 intros D A B.
 pose proof (tap_bit _ _ H _ _ _ A) as U. pose proof (tap_bit _ _ H _ _ _ B) as V.
 assert (T:PhysicalGuard.read d st (id k) (negb (flag st (id h)) && flag st (id l))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ D).
   unfold ev,op,node,join,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read,rd in U,V. rewrite U,V.
   destruct (flag st (id h)),(flag st (id l));reflexivity. }
 rewrite (ReadRoute.bit_value _ _ _ _ T). intro X. exact (proj2 (andb_prop _ _ X)).
Qed.
End Circuit.
End NpcDeepStaTlbMux.
