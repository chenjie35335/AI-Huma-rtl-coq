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

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutStqFastTypeQBHeldValue
 HumaDutStqFastTypeQBDReadAt HumaDutStqFastTypeQBDDecoded HumaDutStqFastTypeQBFProducer
 HumaDutStqFastTypeQBUnited HumaDutStqFastTypeQPlain HumaDutMatchReplay HumaDutCsrPathIqVersion
 HumaDutStqDataTag HumaDutStqFastTypeQBDTag HumaDutStqDataProducer HumaDutPriority.
From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.
Module StqFastTypeQBHeldControl.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer
 StqFastTypeQBDVersion StqFastTypeQBDSample StqFastTypeQBHeldTime.
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> forall a b,span env s j i a b ->
 (forall m h, StqFastTypeQBDReadAt.origin env s a b m h ->
  CsrPathIqVersion.linked env s j i r h b) /\
 (forall k p,last (std s j i) a j k p -> snd v<>0 ->
   once s k (snd v) (fst v) /\ StqFastTypeQBHeldWideTime.pressure s k (snd v) (fst v)).


Lemma name init env s j i a b x : DutTrace.legal init env s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i -> (i<8)%nat ->
 StqFastTypeQPlain.no_atomic s j -> span env s j i a b ->
 MatchReplay.dispatched s j i=x -> inputs env s j i x ->
 StqFastTypeQBDTag.tag s a b=snd (rs2 (fst(s j)) j i x).
Proof.
 intros L Event I N B D0 Y.
 destruct (StqFastTypeQBDSample.replay _ _ _ _ _ _ _ L B) as (r&h&R&W&E).
 pose proof (StqFastTypeQBDDecoded.decoded _ _ _ _ _ _ _ _ _ L I N B W) as Z.
 rewrite D0 in Z. destruct Z as [D F]. pose proof B as B0.
 destruct B as [[_ [_ [A _]]] [J _]]. pose proof (proj1 W) as P.
 pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as C.
 pose proof (bitSlice_bounds 20 25 x) as T. change (0<=bitSlice x 20 25<32) in T.
 change (StqFastTypeQBDLookup.rd (fst(s h)) b=bitSlice x 20 25) in D.
 assert (V:0<=StqFastTypeQBDLookup.rd (fst(s h)) b<33) by (rewrite D;lia).
 rewrite E,(StqFastTypeQBDVersion.version _ _ _ _ _ _ _ C A W V),D.
 unfold rs2. destruct (bitSlice x 20 25=?0) eqn:Z.
 - apply Z.eqb_eq in Z. rewrite Z,(zero _ _ _ h b (MatchPath.earlier _ _ _ _ h L ltac:(lia)) ltac:(lia) (proj1 A)).
   destruct (flag _ _);reflexivity.
 - apply Z.eqb_neq in Z. specialize (F Z).
   change (flag (fst(s h)) (ReadZero.id (StqFastTypeQBDMux.floating b))=false) in F. rewrite F.
   exact (CsrPathIqVersion.sound init env s j i (bitSlice x 20 25) h b L (proj1 (proj2 Event))
      ltac:(lia) ltac:(lia) ltac:(lia) (proj1 (Y Z a b B0) r h (conj R W))).
Qed.
Theorem issued init env s j i a b x k p w : DutTrace.legal init env s j ->
 Priority.event (env j) (env(S j)) (fst(s j)) i -> (i<8)%nat ->
 StqFastTypeQPlain.no_atomic s j -> StqFastTypeQBUnited.pending env s j ->
 span env s j i a b -> MatchReplay.dispatched s j i=x -> inputs env s j i x ->
 last (std s j i) a j k p -> 0<=w ->
 StqDataProducer.result s k p mod 2^w=fetch s (rs2 (fst(s j)) j i x) mod 2^w.
Proof.
 intros L E I N U B X Y K W.
 pose proof (name _ _ _ _ _ _ _ _ L E I N B X Y) as A.
 destruct (StqFastTypeQBFProducer.dispatched _ _ _ _ _ _ _ _ _ L N U B K) as [D O].
 rewrite A in D,O.
 pose proof (proj1 K) as T. pose proof (proj2 (time (fst(s j)) j i x)) as J.
 destruct (active _ _ _ _ _ _ _ k x L E B T) as [P V].
 refine (StqFastTypeQBHeldValue.result_all _ _ _ _ _ _ _ (StqDataTag.prefix _ _ _ _ _ L J) W P V _ D O _).
 - intros m M. destruct (proj1 (proj2 (proj1 (proj1 B))) m ltac:(lia)) as [R [F _]]. exact (conj R F).
 - intro NZ. assert (G:bitSlice x 20 25<>0).
   { intro Z. unfold rs2 in NZ. rewrite Z in NZ. contradiction NZ. reflexivity. }
   exact (proj2 (Y G a b B) k p K NZ).
Qed.
End StqFastTypeQBHeldControl.
