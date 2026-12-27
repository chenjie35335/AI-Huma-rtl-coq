From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutWbRob.

From Huma Require Import HumaDutCsrPathRowLaunch.
From Huma Require Import HumaDutCsrPathRowIssue.

From Huma Require Import HumaDutStqFastTypeQBHeldDest HumaDutStqFastTypeQBHeldSelectAlu.

From Huma Require Import HumaDutStqFastTypeQBHeldUnit1 HumaDutStqFastTypeQBHeldUnit3 HumaDutExDiv.
From Huma Require Import HumaDutNpcDeepLdIqSplit HumaDutStqFastTypeQBHeldStage
 HumaDutStqFastTypeQBHeldLong HumaDutStqFastTypeQBHeldUnit0 HumaDutStqFastTypeQBHeldUnit2.
From Huma Require Import HumaDutStqFastTypeQBHeldMaskPort.
Module NpcDeepLdIqLong.
Import StqFastTypeQBHeldLong StqFastTypeQBHeldSelectAlu NpcDeepLdIqSplit.
Definition admitted (s:nat->IFF) j q c :=
 flag (fst(s q)) (ReadZero.id (ExDiv.accept c))=true /\
 (forall p,(q<p<j)%nat -> flag (fst(s p)) (ReadZero.id (ExDiv.accept c))=false).
Definition front (s:nat->IFF) j u k :=
 exists q,(k<q<j)%nat /\ StqFastTypeQBHeldMaskPort.stage s u k q /\
 match u with
 | O | 2%nat => q=S k
 | 1%nat => admitted s j q ExDiv.lane0
 | 3%nat => admitted s j q ExDiv.lane1
 | _=>False end.
Definition chrono (s:nat->IFF) j u k :=
 flag (fst(s k)) (slow_fire u)=true /\ front s j u k /\
 match u with
 | O | 2%nat => (j=S(S k))
 | 1%nat => forall p,(k<p<j)%nat -> flag (fst(s(S p))) 236917=true
 | 3%nat => forall p,(k<p<j)%nat -> flag (fst(s(S p))) 236930=true
 | _=>False end.
Definition picked (s:nat->IFF) j u :=
 let st:=fst(s j) in exists k, chrono s j u k /\ start s j (Z.to_nat (WbRob.rob_idx st (win u))) u k /\
 StqFastTypeQBHeldDest.dest (fst(s k)) u=WbRob.regtag st (win u).
Lemma link s j u k q : (0<k<q /\ q<j)%nat ->
 flag (fst(s k)) (CsrPathRowLaunch.emit u)=true ->
 WbRob.rob_idx (fst(s j)) (win u)=CsrPathRowIssue.tag (fst(s k)) u ->
 WbRob.regtag (fst(s j)) (win u)=StqFastTypeQBHeldDest.dest (fst(s k)) u ->
 (forall x,(k<=x<q)%nat -> flag (fst(s x)) PhysicalGuard.running=true) ->
 (forall x,(q<=x<j)%nat -> flag (fst(s x)) PhysicalGuard.running=true) ->
 chrono s j u k -> picked s j u.
Proof.
 intros K E X Y P R G. exists k. split;[exact G|]. split;[|exact (eq_sym Y)].
 split;[lia|]. split;[exact E|]. split.
 - rewrite Z2Nat.id;[exact (eq_sym X)|].
   exact (proj1 (bitSlice_bounds 101 108 (word (fst(s j)) (id (WbRob.packet (win u)))))).
 - intros x H. destruct (Nat.lt_ge_cases x q);[apply P|apply R];lia.
Qed.
Import StqFastTypeQBHeldUnit0.
Lemma launch0 init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52738=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 0)=true /\
 word (fst(s j)) 236259=CsrPathRowIssue.tag (fst(s k)) 0 /\
 word (fst(s j)) 236242=StqFastTypeQBHeldDest.dest (fst(s k)) 0 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) /\ flag (fst(s k)) (slow_fire 0)=true /\
 StqFastTypeQBHeldMaskPort.stage s 0 k j.
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&C&X).
 exists k. split;[exact K|]. split;[exact F|]. split;[exact A|]. split;[exact B|].
 split;[exact R|]. split;[exact C|]. exact (conj C (conj X E)).
Qed.
Import StqFastTypeQBHeldUnit1.
Lemma launch1 init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52789=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 1)=true /\
 word (fst(s j)) 236723=CsrPathRowIssue.tag (fst(s k)) 1 /\
 word (fst(s j)) 236706=StqFastTypeQBHeldDest.dest (fst(s k)) 1 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) /\ flag (fst(s k)) (slow_fire 1)=true /\
 StqFastTypeQBHeldMaskPort.stage s 1 k j.
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&C&X).
 exists k. split;[exact K|]. split;[exact F|]. split;[exact A|]. split;[exact B|].
 split;[exact R|]. split;[exact C|]. exact (conj C (conj X E)).
Qed.
Import StqFastTypeQBHeldUnit2.
Lemma launch2 init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52825=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 2)=true /\
 word (fst(s j)) 236781=CsrPathRowIssue.tag (fst(s k)) 2 /\
 word (fst(s j)) 236764=StqFastTypeQBHeldDest.dest (fst(s k)) 2 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) /\ flag (fst(s k)) (slow_fire 2)=true /\
 StqFastTypeQBHeldMaskPort.stage s 2 k j.
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&C&X).
 exists k. split;[exact K|]. split;[exact F|]. split;[exact A|]. split;[exact B|].
 split;[exact R|]. split;[exact C|]. exact (conj C (conj X E)).
Qed.
Import StqFastTypeQBHeldUnit3.
Lemma launch3 init env s j :
 DutTrace.legal init env s j -> (0<j)%nat -> flag (fst(s j)) 52861=true ->
 exists k,(0<k<j)%nat /\ flag (fst(s k)) (CsrPathRowLaunch.emit 3)=true /\
 word (fst(s j)) 236839=CsrPathRowIssue.tag (fst(s k)) 3 /\
 word (fst(s j)) 236822=StqFastTypeQBHeldDest.dest (fst(s k)) 3 /\
 (forall q,(k<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) /\ flag (fst(s k)) (slow_fire 3)=true /\
 StqFastTypeQBHeldMaskPort.stage s 3 k j.
Proof.
 intros L J E. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBHeldStage.launch _ _ _ _ _ _ _ _ _ _ _ L J wired
    (StqFastTypeQBHeldStage.live _ _ _ H (proj1 wired) E)) as (k&K&F&A&B&R&C&X).
 exists k. split;[exact K|]. split;[exact F|]. split;[exact A|]. split;[exact B|].
 split;[exact R|]. split;[exact C|]. exact (conj C (conj X E)).
Qed.
End NpcDeepLdIqLong.
