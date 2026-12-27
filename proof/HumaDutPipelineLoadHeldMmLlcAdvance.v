From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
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

From Huma Require Import HumaDutExMulCapture HumaDutCapture HumaDutExLoadResponse
 HumaDutMatchDecodeBus.

From Huma Require Import HumaDutFrame HumaDutSelect HumaDutPack HumaDutPtwNext HumaDutMatchPipeEdge HumaDutMatchFtqLogic
 HumaDutRobFlags HumaDutReadTree HumaDutPtwNextDirect HumaDutNpcDeepIqBranch HumaDutExMulMask.
Import Frame Select Pack.
From Huma Require Import HumaDutPipelineLoadHeldMmLlcEntryPins HumaDutStqWrite.
Module PipelineLoadHeldMmLlcAdvance.
Import PipelineLoadHeldMmLlcEntryPins.
Definition send st i:=pick st 1 (alloc i)=?1.
Lemma step init env s k i:DutTrace.legal init env s (S k) -> (i<8)%nat ->
 let st:=fst(s k) in let next:=fst(s(S k)) in
 flag next (line i 268702)=true ->
 MatchDecodeBus.powered (env k)=true /\
 (if send st i then
    word next (line i 268696)=word st 268688 /\ word next (line i 268693)=word st 268685
  else flag st (line i 268702)=true /\ word next (line i 268696)=word st (line i 268696) /\ word next (line i 268693)=word st (line i 268693)).
Proof.
 intros L I st nxt V.
 destruct (MatchDecodeBus.reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H R]].
 destruct (DutEdge.at_edge _ _ _ _ L) as [e [J U]].
 destruct (pins i I) as (A&F&G&O&X&Y&Z&B&C&D&E&M&W).
 pose proof (RobFlags.bit_at d st H (alloc i) A) as T. fold (send st i) in T.
 pose proof (PtwNext.land d st H _ _ _ (op (cell i 268702)) (op (remain i)) _ _ W
    (tap_bit d st H _ _ _ Z) (tap_bit d st H _ _ _ B)) as K.
 pose proof (PtwNext.lor d st H _ _ _ (op (hold i)) (tap_expr 1 (alloc i)) _ _ M K T) as Q.
 pose proof (ReadTree.select_bit d st H _ _ _ 2 (op (put i)) (RV.lit 1 0) _ _ false E R (ReadTree.good_bit _ _ _ _ Q)
    ltac:(split;[cbn;lia|reflexivity])) as S0.
 pose proof (Capture.capture _ _ _ J U _ _ _ O) as O0.
 change (word nxt (line i 268702)=word st (id (rst i))) in O0.
 unfold flag in V. rewrite O0 in V. change (flag st (id (rst i))=true) in V.
 rewrite (ReadRoute.bit_value _ _ _ _ S0) in V.
 destruct (MatchDecodeBus.powered (env k)) in V |- *;[split;[reflexivity|]|exact (False_rect _ (Bool.diff_false_true V))].
 pose proof (ExLoadResponse.conditional d st H (ids i) 4 (tap_expr 1 (alloc i)) (node 268685) (node (line i 268693)) _ _ _ ltac:(lia) C T
    (PhysicalPc.get d st H 268685 4 872 7 ltac:(vm_compute;auto)) (PhysicalPc.get d st H _ _ _ _ X)) as D0.
 pose proof (ExLoadResponse.conditional d st H (masters i) 2 (tap_expr 1 (alloc i)) (node 268688) (node (line i 268696)) _ _ _ ltac:(lia) D T
    (PhysicalPc.get d st H 268688 2 872 10 ltac:(vm_compute;auto)) (PhysicalPc.get d st H _ _ _ _ Y)) as M0.
 pose proof (Capture.capture _ _ _ J U _ _ _ F) as VF. pose proof (Capture.capture _ _ _ J U _ _ _ G) as VG.
 change (word nxt (line i 268693)=word st (id (ids i))) in VF.
 change (word nxt (line i 268696)=word st (id (masters i))) in VG.
 rewrite VF,VG,D0,M0. destruct (send st i) in V |- *;[split;reflexivity|].
 rewrite orb_false_r,andb_true_iff in V. exact (conj (proj1 V) (conj eq_refl eq_refl)).
Qed.
End PipelineLoadHeldMmLlcAdvance.
