From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutCsrIrq HumaDutExDiv.

From Huma Require Import HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqDeny HumaDutNpcDeepMaskBase.
Module PipelineWakeClear.
Import ExDiv NpcDeepLdIqDeny.
Lemma single d st b : observed d st -> flag st 89879=false ->
 flag st (id (allbits b))=false /\ word st 53565=word st 165934.
Proof.
 intros H F. pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as Z.
 rewrite F in Z.
 pose proof (LoadLogic.mux _ _ H 53565 288 69 32 89879 (RV.lit 32 4294967295) (node 165934) _ 4294967295 _
   ltac:(vm_compute;reflexivity) ltac:(lia) Z ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H 165934 32 14 707 ltac:(vm_compute;auto))) as X.
 split;[|exact (ExLoadMux.write _ _ H (L 53565 288 69) 32 _ ltac:(vm_compute;auto) (proj2 X))].
 apply (ReadRoute.bit_value d st _ false).
 apply (Frame.compute _ _ H (id (allbits b)) 1 (page (allbits b)) (idx (allbits b)) (VExprUniOp VUniAnd (node 53565))
        _ ltac:(destruct b;vm_compute;reflexivity)).
 pose proof (proj2 X) as P. change (ev d st (node 53565)=value 32 (word st 165934)) in P.
 rewrite (NpcDeepMaskBase.decode _ _ H) in P.
 pose proof (proj1 (PhysicalPc.get d st H 236989 5 849 1017 ltac:(vm_compute;auto))) as B.
 remember (word st 236989) as n.
 unfold ev,node,RV.resize,RV.cast in *. cbn [evalExpr] in *. rewrite P.
 assert (N:(Z.to_nat n<32)%nat) by lia.
 rewrite <- (Z2Nat.id n ltac:(lia)). generalize (Z.to_nat n) N. clear. intros v Y.
 do 32 (destruct v;[reflexivity|]);lia.
Qed.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma permitted b : flag st 89879=false ->
 (flag st 236994=true -> Z.land (word st (id (deps b))) (word st 165934)=0) ->
 flag st (id (kill (lane b)))=false.
Proof.
 intros F K. pose proof (tap_bit _ _ H 89879 287 110 ltac:(vm_compute;auto)) as Z.
 pose proof (CsrIrq.lor _ _ H 53563 288 68 89879 236994 _ _ ltac:(vm_compute;reflexivity)
   Z (tap_bit _ _ H 236994 849 1022 ltac:(vm_compute;auto))) as U.
 pose proof (CsrIrq.land _ _ H (id (alarm b)) (page (alarm b)) (idx (alarm b)) (id (busy (lane b))) 53563 _ _
    ltac:(destruct b;vm_compute;reflexivity) (tap_bit _ _ H _ _ _ (proj1 (checked b))) U) as A.
 pose proof (conflict _ _ H (Tap (id (deps b)) 32 None (page (deps b)) (idx (deps b))) (hit b) (anybits b)
   ltac:(destruct b;vm_compute;auto) ltac:(destruct b;vm_compute;reflexivity) ltac:(destruct b;vm_compute;reflexivity)) as M.
 pose proof (CsrIrq.lor _ _ H (id (gate b)) (page (gate b)) (idx (gate b)) (id (allbits b)) (id (anybits b)) _ _
    ltac:(destruct b;vm_compute;reflexivity)
    (tap_bit _ _ H (id (allbits b)) (page (allbits b)) (idx (allbits b)) ltac:(destruct b;vm_compute;auto)) M) as D.
 pose proof (CsrIrq.land _ _ H (id (kill (lane b))) (page (kill (lane b))) (idx (kill (lane b))) (id (alarm b)) (id (gate b)) _ _
    ltac:(destruct b;vm_compute;reflexivity) A D) as V.
 destruct (single _ _ b H F) as [O J].
 rewrite (ReadRoute.bit_value _ _ _ _ V),F,O,J.
 change (pick st 32 (Tap (id (deps b)) 32 None (page (deps b)) (idx (deps b)))) with (word st (id (deps b))).
 destruct (flag st 236994);[rewrite (K eq_refl)|rewrite andb_false_r];now rewrite ?andb_false_r.
Qed.
End Logic.
End PipelineWakeClear.
