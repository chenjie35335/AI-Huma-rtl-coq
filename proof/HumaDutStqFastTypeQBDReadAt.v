From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutMatchPath HumaDutStqProtocol HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBOrigin.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqProtocol HumaDutStqDataVersion
 HumaDutLoadHistory.

From Huma Require Import HumaDutStqFastTypeQBPayloadFault.

From Huma Require Import HumaDutStqFastTypeQBDClosed.
From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutStqFastTypeQBDProducer HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDMux HumaDutStqFastTypeQBDSample HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBDFinal HumaDutStqFastTypeQBPayloadFault.
Module StqFastTypeQBDReadAt.

Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer
 StqFastTypeQBDVersion StqFastTypeQBDSample.
Definition decoded st b x:=StqFastTypeQBDLookup.rd st b=bitSlice x 20 25 /\
 (bitSlice x 20 25<>0 -> flag st (ReadZero.id (StqFastTypeQBDMux.floating b))=false).
Definition sources (s:nat->IFF) j i a b x h:=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> read_at (fst(s h)) b r=snd v /\
 (forall k p,last (std s j i) a j k p -> snd v<>0 ->
 writes s k (snd v) (StqProtocol.bits (LoadHistory.key x)) (fst v)).
Definition origin env s a b r h:=
 StqFastTypeQBOrigin.accepted (fst(s r)) b /\ sampling env s a b r h.
Definition current env s j i a b x:=
 forall r h,origin env s a b r h -> decoded (fst(s h)) b x /\ sources s j i a b x h.
Theorem bound_at start env s j i a b x :
 DutTrace.legal start env s j -> span env s j i a b -> current env s j i a b x ->
 bound s j i a b x.
Proof.
 intros L B U. destruct (StqFastTypeQBDSample.replay _ _ _ _ _ _ _ L B) as (r&h&R&W&E).
 destruct (U r h (conj R W)) as [[D F] G].
 destruct B as [[_ [_ [A _]]] [J _]]. pose proof (proj1 W) as P.
 pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as C.
 assert (V:0<=StqFastTypeQBDLookup.rd (fst(s h)) b<33).
 { change (StqFastTypeQBDLookup.rd (fst (s h)) b=bitSlice x 20 25) in D. rewrite D. change (0<=Z.land (Z.shiftr x 20) (Z.ones 5)<33). rewrite Z.land_ones by lia. pose proof (Z.mod_pos_bound (Z.shiftr x 20) 32 ltac:(lia)).
   change (0<=Z.shiftr x 20 mod 32<33). lia. }
 change (StqFastTypeQBDLookup.rd (fst (s h)) b=bitSlice x 20 25) in D. unfold bound. cbv zeta. rewrite E,(StqFastTypeQBDVersion.version _ _ _ _ _ _ _ C A W V),D.
 destruct (bitSlice x 20 25=?0) eqn:Z.
 - unfold rs2. rewrite Z. apply Z.eqb_eq in Z. rewrite Z,(zero _ _ _ h b (MatchPath.earlier _ _ _ _ h L ltac:(lia)) ltac:(lia) (proj1 A)).
   destruct (flag _ _);split;[reflexivity|intros k p T N;exfalso;apply N;reflexivity|reflexivity|intros k p T N;exfalso;apply N;reflexivity].
 - apply Z.eqb_neq in Z. specialize (F Z). change (flag (fst(s h)) (ReadZero.id (StqFastTypeQBDMux.floating b))=false) in F. rewrite F. exact (G Z).
Qed.
Definition data env s j i x :=
 StqFastTypeQBPayloadFault.fault (fst(s j)) (qid s j i)=false /\
 StqFastTypeQBDClosed.prior_safe env s j i /\ forall a b,span env s j i a b -> current env s j i a b x.
Theorem reduce start env s j i x :
 DutTrace.legal start env s j -> data env s j i x -> StqFastTypeQBDFinal.data env s j i x.
Proof.
 intros L [D [P U]]. split;[exact D|]. left. split;[exact P|].
 intros a b B. exact (bound_at _ _ _ _ _ _ _ _ L B (U _ _ B)).
Qed.
End StqFastTypeQBDReadAt.
