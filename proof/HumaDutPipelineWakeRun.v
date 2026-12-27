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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutExDiv.

From Huma Require Import HumaDutExDivTag HumaDutExDivSign.

From Huma Require Import HumaDutPipelineWakeDivDelay HumaDutNpcDeepLdIqDeny
 HumaDutStqFastTypeQBWakeWitness HumaDutMatchDecodeBus.
From Huma Require Import HumaDutPipelineWakeForward.
Module PipelineWakeRun.
Import ExDiv ExDivSign NpcDeepLdIqDeny PipelineWakeDivDelay PipelineWakeForward.
Definition progress (s:nat->IFF) b q j :=
 sel (fst(s j)) (busy (lane b))=true /\ (j+count s (lane b) j=q+16)%nat /\
 stored (fst(s j)) b=ExDivTag.tag (fst(s q)) (tags b).
Lemma loop init env s j q b :
 DutTrace.legal init env s j -> (q<j<=q+16)%nat ->
 sel (fst(s q)) (accept (lane b))=true ->
 (forall t,(q<=t<j)%nat -> MatchDecodeBus.powered (env t)=true) ->
 (forall t,(q<t<j)%nat -> sel (fst(s t)) (kill (lane b))=false) ->
 progress s b q j.
Proof.
 induction j as [|j IH];[lia|]. intros L P A R K.
 destruct (step _ _ _ _ b L (R j ltac:(lia))) as [Y [T G]].
 destruct (Nat.eq_dec q j) as [->|N].
 - destruct (T A) as [X V]. rewrite A in Y. split;[exact X|]. split;[lia|exact Y].
 - destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) A ltac:(intros;apply R;lia) ltac:(intros;apply K;lia)) as [X [V W]].
   destruct (G X (K j ltac:(lia))) as [D [_ H]]. destruct (H ltac:(lia)) as [B C].
   rewrite D,W in Y. split;[exact B|]. split;[lia|exact Y].
Qed.
Theorem fast init env s j q b :
 DutTrace.legal init env s (S j) -> (j=q+16)%nat ->
 sel (fst(s q)) (accept (lane b))=true ->
 (forall t,(q<=t<=j)%nat -> MatchDecodeBus.powered (env t)=true) ->
 (forall t,(q<t<=j)%nat -> sel (fst(s t)) (kill (lane b))=false) ->
 let x:=ExDivTag.tag (fst(s q)) (tags b) in snd x=true ->
 StqFastTypeQBWakeWitness.hit_port (fst(s j)) (snd (fst x)).
Proof.
 intros L J A R K x W. pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 destruct (loop _ _ _ _ q b Lj ltac:(lia) A ltac:(intros;apply R;lia) ltac:(intros;apply K;lia)) as [B [C Y]].
 destruct (step _ _ _ _ b L (R j ltac:(lia))) as [_ [_ G]].
 destruct (G B (K j ltac:(lia))) as [_ [D _]].
 destruct (Frame.at_edge _ _ _ _ Lj) as [d H]. fold x in Y. rewrite <-Y in W|-*.
 apply (port _ _ b H);[rewrite D;apply Nat.eqb_eq;lia|exact W].
Qed.
End PipelineWakeRun.
