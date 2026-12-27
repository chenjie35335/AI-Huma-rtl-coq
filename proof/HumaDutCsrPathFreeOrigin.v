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
From Huma Require Import HumaDutFrame HumaDutBus HumaDutPc.
Import Frame Bus PhysicalPc.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.

From Huma Require Import HumaDutGprOrigin HumaDutGprOriginCert HumaDutWb.

From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutStateNextInput HumaDutStateNextSource HumaDutMatchDecodeBus
 HumaDutWbRobOwned.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStqWrite HumaDutGprOrigin HumaDutWbRobOrdinary.
From Huma Require Import HumaDutStateNextFresh HumaDutGprPermitFlow HumaDutGprPositiveFlow
 HumaDutGprOriginCert HumaDutWb.
Module CsrPathFreeOrigin.
Import MatchDecodeBus StateNextInput GprOriginCert.
Definition request st m:=GprPermitFlow.db st m=1 /\ disabled st m=false /\ elim st m=false.
Definition window env (s:nat->IFF) t m p :=
 (0<p<=t)%nat /\ powered (env p)=true /\ take_rename (fst(s p))=true /\
 request (fst(s p)) m /\
 forall k,(p<k<=t)%nat -> powered (env k)=true /\ take_rename (fst(s k))=false.
Definition writer z :=
 StqWrite.cut z 108 1=1 /\ StqWrite.cut z 131 1<>1 /\ StqWrite.cut z 132 1=0.
Lemma normal z e irq : GprOrigin.destination z e irq<>0 -> StqWrite.cut z 132 1=0 -> writer z.
Proof.
 unfold GprOrigin.destination,WB.destination.
 destruct (GprOrigin.get z Permit=?1) eqn:K;[apply Z.eqb_eq in K|contradiction].
 destruct (GprOrigin.get z Suppress=?1) eqn:U.
 - rewrite !andb_false_r. contradiction.
 - apply Z.eqb_neq in U. intros _ T. exact (conj K (conj U T)).
Qed.
Lemma fp d st m : observed d st -> (m<8)%nat ->
 GprPositiveFlow.db GprPositiveFlow.Fp st m<>1 -> disabled st m=false.
Proof.
 intros H M X.
 assert (K:ReadZero.id (StateNextFresh.fp (StateNextFresh.port m))=
    GprPositiveFlow.dec GprPositiveFlow.Fp m) by (do 8 (destruct m;[reflexivity|]);lia).
 pose proof (proj1 (StateNextInput.ports_ok _ M)) as T.
 pose proof (proj1 (PhysicalPc.get d st H _ _ _ _ T)) as R.
 unfold disabled,flag. rewrite K in R |- *.
 change (StqWrite.cut (word st (GprPositiveFlow.dec GprPositiveFlow.Fp m)) 0 1<>1) in X.
 rewrite StqWrite.cut_zero,Z.mod_small in X by lia. exact (proj2 (Z.eqb_neq _ _) X).
Qed.
Lemma trace init env s t m :
 DutTrace.legal init env s t -> (m<8)%nat -> writer (WbRobOrdinary.packet s t m) ->
 exists p, window env s t m p /\ WbRobOwned.rename s t m=alloc (fst(s p)) m.
Proof.
 intros L I. induction t as [|t IH];intros (E&F&B);
 match type of L with DutTrace.legal _ _ _ ?j => change (GprPermitFlow.wb (fst(s j)) m=1) in E end;
 rewrite (GprPermitFlow.dispatch _ _ _ _ _ L I) in E.
 - rewrite (MatchPipeEdge.begin_reset _ _ _ _ L) in E. discriminate.
 - change (GprPositiveFlow.wb GprPositiveFlow.Fp (fst(s(S t))) m<>1) in F.
   change (snd (StateNextInput.packet (fst(s(S t))) m)=0) in B.
   change (exists p,window env s (S t) m p /\ fst (StateNextInput.packet (fst(s(S t))) m)=alloc (fst(s p)) m).
   rewrite (GprPositiveFlow.dispatch _ _ _ _ _ _ L I) in F.
   rewrite (StateNextSource.update _ _ _ _ _ L I) in B |- *.
   destruct (powered (env (S t))) eqn:R;[|discriminate].
   destruct (take_rename (fst(s(S t)))) eqn:Q.
   + destruct (Frame.at_edge _ _ _ _ L) as [d H]. pose proof (fp _ _ _ H I F) as D.
     unfold StateNextInput.result. rewrite D.
     destruct (elim _ _) eqn:M;[discriminate|].
     exists (S t). split;[|reflexivity]. unfold window,request. repeat split;auto;intros;lia.
   + rewrite (GprPermitFlow.latchR _ _ _ _ _ L I) in E.
     rewrite (GprPositiveFlow.latchR _ _ _ _ _ _ L I) in F.
     rewrite (StateNextSource.hold _ _ _ _ _ L I) in B |- *.
     destruct (IH (DutEdge.previous _ _ _ _ L) (conj E (conj F B))) as (p & [J [C [A [D W]]]] & X).
     exists p. split;[|exact X]. split;[lia|]. refine (conj C (conj A (conj D _))).
     intros k K. destruct (Nat.eq_dec k (S t)) as [->|G];[auto|apply W;lia].
Qed.
End CsrPathFreeOrigin.
