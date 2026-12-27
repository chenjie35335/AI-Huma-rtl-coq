From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStateNextInput HumaDutStateNextSource HumaDutMatchDecodeBus.
From Huma Require Import HumaDutMoveFlow HumaDutMoveSample HumaDutStqFastTypeFault
 HumaDutMatchPipeEdge HumaDutMatchLatch.
Module MoveLatch.
Import MatchDecodeBus.
Module Fault:=StqFastTypeFault.
Definition window env (s:nat->IFF) m t p :=
 (S p<=t)%nat /\ powered (env (S p))=true /\ take_rename (fst (s (S p)))=true /\
 StateNextInput.elim (fst (s (S p))) m=true /\
 forall j,(S p<j<=t)%nat -> powered (env j)=true /\ take_rename (fst (s j))=false.
Lemma trace start env s t m :
 DutTrace.legal start env s t -> (m<8)%nat ->
 let st:=fst (s t) in
 snd (StateNextInput.packet st m)=1 ->
 exists p, window env s m t p /\
 MatchLatch.packet (word st (in_key m))=decoded (fst (s (S p))) m /\
 Fault.wb st m=Fault.db (fst (s (S p))) m.
Proof.
 intros L I. cbv zeta. revert L.
 induction t as [|t IH];intro L;
 rewrite (StateNextSource.update _ _ _ _ _ L I).
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L). discriminate.
 - rewrite (input_rename _ _ _ _ _ L I),(Fault.dispatch _ _ _ _ _ L I).
   destruct (powered (env (S t))) eqn:A;[|discriminate].
   destruct (take_rename (fst (s (S t)))) eqn:T.
   + intro X. exists t. split;[|split;reflexivity].
     refine (conj (Nat.le_refl _) (conj A (conj T (conj _ _)))).
     * destruct (StateNextInput.elim _ _) eqn:D;[reflexivity|].
       discriminate.
     * intros;lia.
   + rewrite (StateNextSource.hold _ _ _ _ _ L I),(Fault.latchR _ _ _ _ _ L I).
     intro X. destruct (IH (DutEdge.previous _ _ _ _ L) X) as (p & [B [C [D [F G]]]] & R & W).
     exists p. split.
     * split;[lia|]. refine (conj C (conj D (conj F _))).
       intros j J. destruct (Nat.eq_dec j (S t)) as [->|N];[auto|apply G;lia].
     * exact (conj (eq_trans (MatchPipeEdge.rename _ _ _ _ _ L I) R) W).
Qed.
Lemma bits start env s p m :
 DutTrace.legal start env s (S p) -> (m<8)%nat ->
 MoveFlow.db (fst (s (S p))) m=MoveSample.key_at (fst (s p)) m.
Proof.
 intros L I. destruct (DutEdge.at_edge _ _ _ _ L) as [e [H U]].
 destruct (MoveFlow.layout m I) as (_ & _ & _ & F).
 unfold MoveFlow.db. rewrite (MatchPipeEdge.capture _ _ _ _ _ _ _ _ _ _ _ _ H U F ltac:(lia)).
 unfold MoveSample.key_at,MoveSample.keybit,MoveFlow.off,high. cbn [pick offset key].
 replace (1392-Z.of_nat m*178-12) with (1380-178*Z.of_nat m) by lia. reflexivity.
Qed.
End MoveLatch.
