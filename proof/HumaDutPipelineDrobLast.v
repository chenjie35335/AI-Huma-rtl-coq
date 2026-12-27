From Huma Require Import HumaDutStore.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutTrace HumaDutEdge.

Import HumaNative.

From Huma Require Import HumaDutStqStaMode HumaDutWalkNext.

From Huma Require Import HumaDutNpcDeepStaTlbRecord HumaDutNpcDeepStaTlbChannel
 HumaDutPtwNextDrobCheck HumaDutPtwNextDrobStep HumaDutPtwNextDrobHistory HumaDutPtwNextDrobRead
 HumaDutPtwNextDrob HumaDutPtwNextDport HumaDutPipelineSv32Store HumaDutStqStaMode HumaDutCapture
 HumaDutMatchFtqLogic.

From Huma Require Import HumaDutNpcDeepStaTlbLast HumaDutNpcDeepStaTlbRoute HumaDutNpcDeepStaTlbPins
 HumaDutMatchDecodeBus HumaDutCsrIrq HumaDutGuard HumaDutReadRoute.
From Huma Require Import HumaDutPipelineDrobNonzero HumaDutWbRobEdge HumaDutWbRobRest HumaDutWbRobRetained
 HumaDutNpcDeepStaTlbOwner HumaDutWbRobCapture HumaDutWbRobGeneration.
Module PipelineDrobLast.
Import PtwDrobHistory PtwDrobCheck NpcDeepStaTlbPins NpcDeepStaTlbRoute.
Lemma armed init env s k n:DutTrace.legal init env s k -> (n<128)%nat ->
 DutTrace.signal (env k) reset_n_id 1 1 -> WbRobEdge.replaced (fst(s k)) n=false ->
 live (fst(s k)) (Z.of_nat n).
Proof.
 intros L N [_ X] R. destruct (MatchDecodeBus.reset _ _ _ _ L) as [d [H B]].
 assert (Z0:MatchDecodeBus.powered (env k)=true).
 { unfold MatchDecodeBus.powered,flag,word. change (sfind 2 (env k)=NativeStore.value 1 1) in X. rewrite X;reflexivity. }
 rewrite Z0 in B.
 assert (D:PhysicalGuard.read d (fst(s k)) 103886 false).
 { apply (compute _ _ H 103886 1 12 1237 (VExprUniOp VUniNot (node 2)) _ ltac:(vm_compute;reflexivity)).
   unfold node,ev,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in B. rewrite B. reflexivity. }
 assert (M:forallb (fun i=>id (PipelineDrobNonzero.other (Z.of_nat i)) =? id (WbRobRest.alloc (WbRobEdge.entry i))) (seq 0 128)=true)
   by (vm_compute;reflexivity).
 apply forallb_forall with (x:=n) in M;[|apply in_seq;lia]. apply Z.eqb_eq in M.
 destruct (PipelineDrobNonzero.clear (Z.of_nat n) ltac:(lia)) as [A C].
 pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ C D (tap_bit _ _ H _ _ _ A)) as T.
 unfold live. rewrite (ReadRoute.bit_value _ _ _ _ T),M. exact R.
Qed.
Lemma avoids st q xs:route st q xs=None -> NpcDeepStaTlbOwner.avoids st q xs.
Proof.
 induction xs as [|x xs IH];[intros _ a A;contradiction|].
 cbn [route]. destruct (fire st q x) eqn:F;[discriminate|].
 intros G a [<-|A] V;[unfold fire in F;rewrite V,andb_true_l in F;now apply Z.eqb_neq|exact (IH G a A V)].
Qed.
Definition silent (s:nat->IFF) a j n:=forall k,(a<k<j)%nat -> NpcDeepStaTlbOwner.avoids (fst(s k)) (Z.of_nat n) lanes.
Lemma history init env s a j n:DutTrace.legal init env s j -> (n<128)%nat ->
 (forall k,(a<k<j)%nat -> live (fst(s k)) (Z.of_nat n)) ->
 silent s a j n \/ exists k c,(a<k<j)%nat /\ In c PtwDport.channels /\ last_write s j (Z.of_nat n) k (id (PtwDport.result c)).
Proof.
 induction j as [|j IH];intros L N V;[left;intros k K;lia|].
 destruct (le_lt_dec j a);[left;intros k K;lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as M.
 destruct (selected (fst(s j)) (Z.of_nat n)) as [p|] eqn:Sel.
 - right. destruct (PipelineDrobNonzero.channel _ _ _ _ (Z.of_nat n) p M ltac:(lia) Sel) as (c&C&->).
   exists j,c. split;[lia|split;[exact C|split;[lia|split;[apply V;lia|split;[exact Sel|intros;lia]]]]].
 - destruct (IH M N ltac:(intros;apply V;lia)) as [G|(k&c&K&C&_&A&B&D)].
   + left. intros k K. destruct (Nat.eq_dec k j) as [->|];[|apply G;lia].
     apply avoids. rewrite <- (selected_at _ _ _ _ (Z.of_nat n) M ltac:(lia)). exact Sel.
   + right. exists k,c. split;[lia|split;[exact C|split;[lia|split;[exact A|split;[exact B|]]]]].
     intros t T. destruct (Nat.eq_dec t j) as [->|];[split;[apply V;lia|exact Sel]|apply D;lia].
Qed.
End PipelineDrobLast.
