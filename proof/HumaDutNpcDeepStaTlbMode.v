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

Import Bus ReadZero.

From Huma Require Import HumaDutTrace HumaDutReadRoute HumaDutStq HumaDutStqWrite
 HumaDutStqStaTrRows HumaDutStqStaBare HumaDutStqStaRequest HumaDutStqStaResult.
Import StqStaRequest StqStaBare StqStaTrRows.

From Huma Require Import HumaDutPtwNextAccess HumaDutReclaim.
Module NpcDeepStaTlbMode.
Definition ln (p:Stq.pin):=L (Stq.id p) (Stq.pg p) (Stq.ix p).
Definition port a:=a=a0 \/ a=a1 \/ a=a2.
Definition u a:=tr a.
Definition direct st:=(PtwAccess.effective st false=?3)||negb (Z.testbit (word st 235481) 31).
Definition addr st a:=word st (Stq.id (translated (tr a))).
Definition valid st a:=StqWrite.flag_of st (success (resp (tr a)))=true.
Definition bypass st a:=StqWrite.flag_of st (StqStaBare.direct (tr a)).
Lemma privilege d st:observed d st -> StqStaResult.direct st=direct st.
Proof.
 intro H. unfold StqStaResult.direct,direct. rewrite <- (PtwAccess.privilege _ _ H).
 change ((word st 93916=?3)||negb (bitSlice (word st 235481) 31 (31+1)=?1)=((word st 93916=?3)||negb (Z.testbit (word st 235481) 31))).
 rewrite Reclaim.extract by lia. reflexivity.
Qed.
Lemma control d st a:observed d st -> port a -> valid st a ->
 StqWrite.flag_of st (active (tr a))=true /\ StqWrite.flag_of st (ok_resp (tr a))=true /\
 bypass st a=direct st.
Proof.
 intros H I V.
 assert (C:StqStaBare.cert (tr a)).
 { destruct StqStaBare.checked as (_&X&Y&Z0). destruct I as [->|[->| ->]];assumption. }
 destruct C as (A&B&D&E&_&_&X&Y&Z0&U&_).
 pose proof (StqWrite.flagbit _ _ H _ A) as R.
 pose proof (StqWrite.flagbit _ _ H bare (proj1 StqStaBare.checked)) as F.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ X R F) as K.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Y R (StqWrite.flagbit _ _ H (ok_tag (tr a)) D)) as P.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ Z0 (StqWrite.flagbit _ _ H (req_ok (tr a)) E) P) as Q.
 pose proof (Stq.conjunction _ _ H _ _ _ _ _ U Q (StqWrite.flagbit _ _ H (ok_resp (tr a)) B)) as J.
 unfold valid,StqWrite.flag_of in V. rewrite (ReadRoute.bit_value _ _ _ _ J),!andb_true_iff in V.
 destruct V as [[_ [T _]] G]. split;[exact T|]. split;[exact G|].
 unfold bypass,StqWrite.flag_of at 1. rewrite (ReadRoute.bit_value _ _ _ _ K),T,
    (StqStaResult.bare_eq _ _ H),(privilege _ _ H). reflexivity.
Qed.
Lemma issued init env s k q p:DutTrace.legal init env s k ->
 StqStaResult.returned env s k q=Some p ->
 exists a, port a /\ StqStaResult.grant (fst(s k)) q=Some a /\ valid (fst(s k)) a /\
 word (fst(s k)) (Stq.id (request (tr a)))=request_at env s k a /\
 p=(if direct (fst(s k)) then request_at env s k a else addr (fst(s k)) a).
Proof.
 intros L. destruct (Frame.at_edge _ _ _ _ L) as [d H]. unfold StqStaResult.returned.
 destruct (StqStaResult.grant (fst(s k)) q) as [a|] eqn:G;[|discriminate].
 destruct (StqWrite.flag_of _ _) eqn:R;[|discriminate].
 intro X. injection X as <-.
 assert (I:port a).
 { unfold StqStaResult.grant in G. destruct (StqWrite.flag_of (fst(s k)) (h2 (gates q))),(StqWrite.flag_of (fst(s k)) (h1 (gates q))),(StqWrite.flag_of (fst(s k)) (h0 (gates q)));try discriminate;injection G as <-;unfold port;auto. }
 assert (C:StqStaRequest.cert a /\ StqStaBare.cert (tr a)).
 { destruct StqStaRequest.checked as (_&_&_&_&_&_&A&B&D).
   destruct StqStaBare.checked as (_&X&Y&Z0). destruct I as [->|[->| ->]];split;assumption. }
 destruct C as [W (_&_&_&_&P&Q&_)].
 pose proof (StqStaRequest.on_trace _ _ _ _ _ L W) as A.
 exists a. split;[exact I|]. split;[reflexivity|]. split;[exact R|]. split;[exact A|].
 rewrite (privilege _ _ H),<-A. apply Z.mod_small. destruct (direct _).
 - exact (proj1 (StqWrite.full _ _ H (request (tr a)) 32 ltac:(lia) P)).
 - exact (proj1 (StqWrite.full _ _ H (translated (tr a)) 32 ltac:(lia) Q)).
Qed.
End NpcDeepStaTlbMode.
