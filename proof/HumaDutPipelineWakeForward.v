From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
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
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutExDiv.

From Huma Require Import HumaDutExDivTag HumaDutExDivSign HumaDutExDivTrace
 HumaDutStqFastTypeQBHeldDiv.

From Huma Require Import HumaDutPipelineWakeDivDelay HumaDutNpcDeepLdIqDeny HumaDutCsrIrq
 HumaDutStqFastTypeQBWakeWitness HumaDutMatchDecodeBus.
Module PipelineWakeForward.
Import ExDiv ExDivSign NpcDeepLdIqDeny PipelineWakeDivDelay.
Definition path (b:bool) := if b then path1 else path0.
Definition tags (b:bool) := if b then ExDivTag.tags1 else ExDivTag.tags0.
Lemma valid b : ExDivTag.valid (lane b) (path b) (tags b).
Proof. destruct b;[exact ExDivTag.checked1|exact ExDivTag.checked0]. Qed.
Definition stored st b := DC.dest (saved st (path b)).
Lemma port d st b : observed d st -> sel st (done (lane b))=true ->
 snd (stored st b)=true -> StqFastTypeQBWakeWitness.hit_port st (snd (fst (stored st b))).
Proof.
 intros H D W. destruct b.
 - exists 19%nat. split;[lia|].
   change (flag st 34859 && (word st 236920=?word st 236920)=true).
   change (flag st 56890=true) in D. change (flag st 236919=true) in W.
   rewrite Z.eqb_refl,andb_true_r. rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 34859 322 701 56890 236919 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 56890 315 304 ltac:(vm_compute;auto)) (tap_bit _ _ H 236919 849 947 ltac:(vm_compute;auto)))),D,W. reflexivity.
 - exists 23%nat. split;[lia|].
   change (flag st 34855 && (word st 236907=?word st 236907)=true).
   change (flag st 56811=true) in D. change (flag st 236906=true) in W.
   rewrite Z.eqb_refl,andb_true_r. rewrite (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H 34855 322 697 56811 236906 _ _
    ltac:(vm_compute;reflexivity) (tap_bit _ _ H 56811 315 301 ltac:(vm_compute;auto)) (tap_bit _ _ H 236906 849 934 ltac:(vm_compute;auto)))),D,W. reflexivity.
Qed.
Lemma step init env s j b : DutTrace.legal init env s (S j) -> MatchDecodeBus.powered (env j)=true ->
 let st:=fst(s j) in let after:=fst(s(S j)) in let c:=lane b in
 stored after b=(if sel st (accept c) then ExDivTag.tag st (tags b) else stored st b) /\
 (sel st (accept c)=true -> sel after (busy c)=true /\ count s c (S j)=15%nat) /\
 (sel st (busy c)=true -> sel st (kill c)=false -> sel st (accept c)=false /\
    sel st (done c)=Nat.eqb (count s c j) O /\
    ((0<count s c j)%nat -> sel after (busy c)=true /\ count s c (S j)=Nat.pred (count s c j))).
Proof.
 intros L P st after c.
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&U&R&Y).
 assert (X:ExDivTrace.rst env j=true) by exact P. rewrite X in Y.
 split;[exact (ExDivTag.tags_capture _ _ _ H U R Y _ _ _ (valid b))|].
 destruct (control _ _ H c _ true StqFastTypeQBHeldDiv.dummy (DC.load StqFastTypeQBHeldDiv.dummy)
   (0,0) (checked b) U Y) as [D [F [_ [Q T]]]].
 unfold count,sel,st,after. unfold ExDivTrace.st in D,F,Q,T. rewrite D,F,Q,T.
 unfold DC.busy_d,DC.cnt_d. split.
 - intro A. rewrite A. split;reflexivity.
 - intros B K. unfold DC.accept,DC.complete,DC.live,drive,state.
   cbn [DC.busy DC.cnt DC.cancel DC.en DC.consume]. rewrite B,K,andb_false_r.
   split;[reflexivity|]. split;[reflexivity|].
   intro G. rewrite (proj2 (Nat.eqb_neq (Z.to_nat (word (fst(s j)) (id (cnt c)))) O) ltac:(lia)),!andb_false_r. split;reflexivity.
Qed.
End PipelineWakeForward.
