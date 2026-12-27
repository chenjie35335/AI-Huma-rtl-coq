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

From Huma Require Import HumaDutPtwNextDPaths.
From Huma Require Import HumaDutPtwNextDChoice HumaDutPtwNextDSolve.
From Huma Require Import HumaDutNpcDeepStaTlbPath HumaDutPtwNextDChain.
From Huma Require Import HumaDutNpcDeepStaTlbChainPpn.
From Huma Require Import HumaDutNpcDeepStaTlbSource.
Module NpcDeepStaTlbPropagate.
Import PtwDPaths PtwDChoice PtwDChain PtwDSolve NpcDeepStaTlbChainPpn.
Import NpcDeepStaTlbSource.
Definition links x:= prior (relay_of x)=id(prev x) /\ stop_at (relay_of x)=id(terminal x).
Lemma row i:(i<7)%nat -> links (port i) /\ In (relay_of (port i)) rows.
Proof.
 intro I. assert (Q:relay_of(port i)=nth i rows (Relay 0 0 0 Stop stage0) /\ links (port i)).
 { do 7 (destruct i;[repeat split; reflexivity|]);lia. }
 split;[exact (proj2 Q)|]. rewrite (proj1 Q). apply nth_In. exact I.
Qed.
Lemma propagate d st i h (H:observed d st) (U:routed d st)
 (I:(i<7)%nat) (J:(8<=h<29)%nat):
 let x:=port i in let r:=relay_of x in let j:=Z.of_nat h in
 (id(prev x)<>0 -> sense st (id(prev x),j+1)=sense st (ppn j)) ->
 sense st (fst(dest(body r)),j+1)=sense st (ppn j).
Proof.
 intros x r j P.
 destruct (row i I) as [[A B] C]. fold x r in A,B,C.
 pose proof (proj1 (forallb_forall _ _) NpcDeepStaTlbChainPpn.all r C) as E.
 pose proof (proj1 (forallb_forall _ _) E h (proj2 (in_seq 21 8 h) ltac:(lia))) as M.
 unfold run in M. rewrite NpcDeepStaTlbPath.cached in M.
 refine (NpcDeepStaTlbPath.sound _ _ _ H U (sense st (ppn j)) _ _ _ _ _ M).
 - unfold targets. rewrite A,B. cbn [app In]. intros p [<-|[<-|X]];[reflexivity| |].
   + exact (source _ _ x j H (proj1 (forallb_forall _ _) checked i (proj2 (in_seq 7 0 i) ltac:(lia))) ltac:(unfold j;lia) P).
   + destruct (id(prev x)=?0) eqn:Y;[contradiction|]. destruct X as [<-|[]]. apply P. now apply Z.eqb_neq.
 - intros a b [].
Qed.
Definition aligned st k:=forall j,8<=j<29 -> sense st (k,j+1)=sense st (ppn j).
Lemma paths d st (H:observed d st) (U:routed d st):
 aligned st 286013 /\ aligned st 285424 /\ aligned st 284900 /\ aligned st 284384.
Proof.
 assert (K:forall j,8<=j<29 -> sense st (286013,j+1)=sense st (ppn j) /\
   sense st (285424,j+1)=sense st (ppn j) /\ sense st (284900,j+1)=sense st (ppn j) /\
   sense st (284384,j+1)=sense st (ppn j)).
 { intros n N. rewrite <- (Z2Nat.id n ltac:(lia)). set (h:=Z.to_nat n). assert (J:(8<=h<29)%nat) by (unfold h;lia).
   pose proof (propagate d st 0%nat h H U ltac:(lia) J ltac:(intro X; apply False_rect; apply X; reflexivity)) as B0.
   pose proof (propagate d st 1%nat h H U ltac:(lia) J (fun _=>B0)) as B1.
   pose proof (propagate d st 2%nat h H U ltac:(lia) J (fun _=>B1)) as B2.
   pose proof (propagate d st 3%nat h H U ltac:(lia) J (fun _=>B2)) as B3.
   pose proof (propagate d st 4%nat h H U ltac:(lia) J (fun _=>B3)) as B4.
   pose proof (propagate d st 5%nat h H U ltac:(lia) J (fun _=>B4)) as B5.
   pose proof (propagate d st 6%nat h H U ltac:(lia) J (fun _=>B5)) as B6.
   exact (conj B3 (conj B4 (conj B5 B6))). }
 repeat split;intros j J; specialize (K j J);tauto.
Qed.
End NpcDeepStaTlbPropagate.
