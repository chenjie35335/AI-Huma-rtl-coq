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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqWrite HumaDutEdge HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray.
Import StqWrite LdOwnerPins LdOwnerUpdate ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutPipelineLoadPaSelect HumaDutExLoadAgHistory.
From Huma Require Import HumaDutPipelineLoadPaStep HumaDutLdOwnerHistory.
Module PipelineLoadPaHistory.
Import PipelineLoadPaSelect PipelineLoadPaStep.
Definition last (s:nat->IFF) q a k p:=(a<=p<k)%nat /\ hit (fst(s p)) q=true /\
 forall u,(p<u<k)%nat -> hit (fst(s u)) q=false.
Definition absent (s:nat->IFF) q a k:=forall u,(a<=u<k)%nat -> hit (fst(s u)) q=false.
Lemma stable init env s j q :
 DutTrace.legal init env s (S j) -> 0<=q<64 ->
 let st:=fst(s j) in result (fst(s(S j))) q =
 if allocated st q then (0,0)
 else if hit st q then (1,addr st q)
 else if accepted st q then (0,0) else result st q.
Proof.
 intros L B st.
 pose proof (raw _ _ _ _ _ L B) as U. fold st in U.
 unfold registers in U. unfold result at 1.
 destruct (allocated st q).
 - injection U as X Y. rewrite X,Y. reflexivity.
 - destruct (hit st q).
   + injection U as X Y. rewrite X,Y.
     unfold addr,grab,cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
     rewrite Z.mod_mod by lia. reflexivity.
   + destruct (accepted st q).
     * injection U as X Y. rewrite X,Y. reflexivity.
     * unfold result in *. injection U as X Y. rewrite X,Y,!Z.mod_mod by lia. reflexivity.
Qed.
Lemma history init env s k q n a :
 DutTrace.legal init env s k -> 0<=q<64 -> ExLoadAgHistory.paired s k q n a ->
 let r:=result (fst(s k)) q in
 (r=(0,0) /\ absent s q a k) \/ (exists p,last s q a k p /\ r=(1,addr (fst(s p)) q)).
Proof.
 intros L B [Y [N [A [D R]]]]. apply LdOwnerHistory.most_recent in Y as [_ [F V]].
 induction k as [|k IH];[lia|]. cbv zeta. rewrite (stable _ _ _ _ _ L B),(V k ltac:(lia)).
 destruct (hit (fst(s k)) q) eqn:C.
 - right. exists k. split;[repeat split;try assumption;lia|reflexivity].
 - destruct (Nat.eq_dec a k) as [->|Ne].
   + rewrite D. left;split;[reflexivity|]. intros u P. replace u with k by lia. exact C.
   + rewrite (R k ltac:(lia)).
     destruct (IH (DutEdge.previous _ _ _ _ L) (fun m T=>V m ltac:(lia)) ltac:(lia)
       (fun m T=>R m ltac:(lia))) as [[X W]|[p [[T [Q U]] Z]]].
     * left;split;[exact X|]. intros u P. destruct (Nat.eq_dec u k) as [->|];[exact C|apply W;lia].
     * right;exists p. split;[|exact Z]. split;[lia|]. split;[exact Q|].
       intros u P. destruct (Nat.eq_dec u k) as [->|];[exact C|apply U;lia].
Qed.
Lemma latest init env s k q n a p :
 DutTrace.legal init env s k -> 0<=q<64 -> ExLoadAgHistory.paired s k q n a ->
 last s q a k p -> result (fst(s k)) q=(1,addr (fst(s p)) q).
Proof.
 intros L B A [T [E R]]. destruct (history _ _ _ _ _ _ _ L B A) as [[_ U]|[u [[I [Y D]] W]]].
 - rewrite (U _ T) in E. discriminate.
 - destruct (Nat.lt_trichotomy u p) as [H|[->|H]];[rewrite (D p ltac:(lia)) in E;discriminate|exact W|].
   rewrite (R u ltac:(lia)) in Y. discriminate.
Qed.
End PipelineLoadPaHistory.
