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
From Huma Require Import HumaDutFrame HumaDutEdge HumaDutStqFastTypeQBHeldPressure HumaDutStqFastTypeQBHeldMul0 HumaDutStqFastTypeQBHeldMul2.
Module StqFastTypeQBHeldBound.
Import StqFastTypeQBHeldLocked StqFastTypeQBHeldWalk StqFastTypeQBFwdRoute StqFastGate.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer
 StqFastTypeQBHeldTime.

Definition pressure (s:nat->IFF) k a t :=
 forall i,(4<=i<27)%nat -> StqDataMerge.hit (fst(s k)) a (feed i)=true ->
 ~priority (fst(s k)) i ->
 (exists c,opcode (fst(s k)) i c) /\ (S k<t)%nat /\ carried (fst(s(S k))) i.
Theorem immediate init env s k i a :
 DutTrace.legal init env s (S k) -> DutTrace.signal (env k) reset_n_id 1 1 ->
 StqDataMerge.hit (fst(s k)) a (feed i)=true -> ~priority (fst(s k)) i ->
 carried (fst(s(S k))) i -> ((i=?18)%nat || (i=?22)%nat)=false ->
 priority (fst(s(S k))) i.
Proof.
 intros L R G N C B. destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { discriminate B. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag (fst(s k)) 56756=true).
   { change (flag (fst(s k)) 56756<>false) in N. destruct (flag _ _);congruence. }
   exact (StqFastTypeQBHeldMul2.free _ _ _ _ L R (grant20 _ _ _ H G) W). }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { discriminate B. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { contradiction. }
 destruct i as [|i].
 { assert (W:flag (fst(s k)) 56672=true).
   { change (flag (fst(s k)) 56672<>false) in N. destruct (flag _ _);congruence. }
   exact (StqFastTypeQBHeldMul0.free _ _ _ _ L R (grant25 _ _ _ H G) W). }
 destruct i;contradiction.
Qed.
Theorem release init env s k a t :
 DutTrace.legal init env s t -> ready env s k t ->
 pressure s k a t -> StqFastTypeQBHeldPressure.pressure s k a t.
Proof.
 intros L R Q i I G N.
 destruct (Q i I G N) as [C [T B]]. split;[exact C|].
 unfold StqFastTypeQBHeldPressure.blocked.
 destruct ((i=?18)%nat || (i=?22)%nat) eqn:J;[auto|].
 exists (S k). split;[lia|]. split.
 - exact (immediate _ _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S k) L ltac:(lia))
     (proj1 (R k ltac:(lia))) G N B J).
 - intros p P _ _. replace p with k by lia. exact B.
Qed.
Definition inputs env s j i x :=
 let r:=bitSlice x 20 25 in let v:=rs2 (fst(s j)) j i x in
 r<>0 -> forall a b,span env s j i a b ->
 (forall m h, StqFastTypeQBDReadAt.origin env s a b m h ->
  CsrPathIqVersion.linked env s j i r h b) /\
 (forall k p,last (std s j i) a j k p -> snd v<>0 ->
   once s k (snd v) (fst v) /\ pressure s k (snd v) (fst v)).



Theorem reduce init env s j i x :
 DutTrace.legal init env s j -> inputs env s j i x -> StqFastTypeQBHeldPressure.inputs env s j i x.
Proof.
 intros L Y Z a b B. destruct (Y Z a b B) as [Q W]. split;[exact Q|].
 intros k p K NZ. destruct (W k p K NZ) as [D U]. split;[exact D|].
 pose proof (proj1 K) as T. pose proof (time (fst(s j)) j i x) as J.
 refine (release _ _ _ k _ _ (StqDataTag.prefix _ _ _ _ _ L (proj2 J)) _ U).
 intros n M. destruct (proj1 (proj2 (proj1 (proj1 B))) n ltac:(lia)) as [R [F _]].
 exact (conj R F).
Qed.
End StqFastTypeQBHeldBound.
