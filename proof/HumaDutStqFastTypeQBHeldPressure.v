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

From Huma Require Import HumaDutStqFastTypeQBHeldControl HumaDutStqFastTypeQBHeldLocked
 HumaDutStqFastTypeQBHeldDiv HumaDutStqFastTypeQBHeldWalk HumaDutStqFastTypeQBFwdRoute
 HumaDutStqFastGate HumaDutStqDataMerge HumaDutExDiv HumaDutExDivWin.
From Huma Require Import HumaDutStqFastTypeQBHeldWideTime.
Module StqFastTypeQBHeldPressure.
Import StqFastTypeQBHeldLocked StqFastTypeQBHeldWalk StqFastTypeQBFwdRoute StqFastGate.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer
 StqFastTypeQBHeldTime.
Definition blocked (s:nat->IFF) k a t i :=
 if Nat.eqb i 18 || Nat.eqb i 22 then
  (S k<t)%nat /\ carried (fst(s(S k))) i
 else
  exists q,(k<q<t)%nat /\ priority (fst(s q)) i /\
  forall p,(k<=p<q)%nat -> ~priority (fst(s p)) i ->
   StqDataMerge.hit (fst(s p)) a (feed i)=true -> carried (fst(s(S p))) i.
Definition pressure (s:nat->IFF) k a t :=
 forall i,(4<=i<27)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 ~priority (fst(s k)) i ->
 (exists c,opcode (fst(s k)) i c) /\ blocked s k a t i.
Theorem completion_on_trace init env s k a t :
 DutTrace.legal init env s t -> ready env s k t -> (k<t)%nat ->
 pressure s k a t -> completion s k a t.
Proof.
 intros L R B U i I G.
 destruct (decide (fst(s k)) i) as [P|N].
 { exists k. split;[lia|]. split;[exact P|]. split;intros;lia. }
 destruct (U i I G N) as [C W]. unfold blocked in W.
 destruct ((i=?18)%nat || (i=?22)%nat) eqn:Q.
 - destruct W as [T A].
   refine (march _ _ _ _ _ _ a (S k) L R ltac:(lia) _ (fun _ => C) _ G).
   + apply orb_true_iff in Q as [Y|Y]; apply Nat.eqb_eq in Y;subst i.
     * assert (X:flag (fst(s k)) 56890=true).
       { change (flag (fst(s k)) 56890<>false) in N. destruct (flag _ _);congruence. }
       exact (StqFastTypeQBHeldDiv.free _ _ _ _
         _ _ (StqDataTag.prefix _ _ _ _ (S k) L ltac:(lia)) ExDiv.checked1 ExDivWin.checked1 X).
     * assert (X:flag (fst(s k)) 56811=true).
       { change (flag (fst(s k)) 56811<>false) in N. destruct (flag _ _);congruence. }
       exact (StqFastTypeQBHeldDiv.free _ _ _ _
         _ _ (StqDataTag.prefix _ _ _ _ (S k) L ltac:(lia)) ExDiv.checked0 ExDivWin.checked0 X).
   + intros p Z _ _. replace p with k by lia. exact A.
 - destruct W as (q&T&P&A).
   exact (march _ _ _ _ _ _ a q L R ltac:(lia) P (fun _=> C) A G).
Qed.
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> forall a b,span env s j i a b ->
 (forall m h, StqFastTypeQBDReadAt.origin env s a b m h ->
  CsrPathIqVersion.linked env s j i r h b) /\
 (forall k p,last (std s j i) a j k p -> snd v<>0 ->
   once s k (snd v) (fst v) /\ pressure s k (snd v) (fst v)).



Theorem reduce init env s j i x :
 DutTrace.legal init env s j -> inputs env s j i x -> StqFastTypeQBHeldControl.inputs env s j i x.
Proof.
 intros L Y Z a b B. destruct (Y Z a b B) as [Q W]. split;[exact Q|].
 intros k p K NZ. destruct (W k p K NZ) as [D U]. split;[exact D|].
 pose proof (proj1 K) as T. pose proof (time (fst(s j)) j i x) as J.
 apply StqFastTypeQBHeldWideTime.prior.
 refine (completion_on_trace _ _ _ k _ _ (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) _ ltac:(lia) U).
 intros n M. destruct (proj1 (proj2 (proj1 (proj1 B))) n ltac:(lia)) as [R [F _]].
 exact (conj R F).
Qed.
End StqFastTypeQBHeldPressure.
