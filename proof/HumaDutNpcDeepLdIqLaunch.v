From Coq Require Import List ZArith Bool Lia.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From Huma Require Import HumaDutFrame HumaDutBus.
From coqutil.Z Require Import BitOps.
Import Frame Bus.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
From Huma Require Import HumaDutWbRob HumaDutWbRobRetained HumaDutLoadCore HumaDutReadZero.
From Huma Require Import HumaDutCsrPathRowLaunch HumaDutStqFastTypeQBHeldSelectAlu HumaDutReadZero
 HumaDutGprOpIq HumaDutStqFastTypeQBHeldOneIssue HumaDutGprIqLayout.

From Huma Require Import HumaDutBus.
From Huma Require Import HumaDutNpcDeepLdIqTicket HumaDutNpcDeepLdIqSplit HumaDutPipelineDispatch
 HumaDutArbExec.

Module NpcDeepLdIqLaunch.
Import ListNotations.
Import LoadLogic WbRobRetained StqFastTypeQBHeldOneIssue GprIqLayout StqFastTypeQBHeldSelectAlu.
Definition left u:=nth u [333944;333931;333694;333607;333542;333493] 0.
Definition right u:=nth u [332044;331948;331898;331843;331762;331706] 0.
Definition data (st after:State) u :=
 word st (left u)=word after 215200 /\ word st (right u)=word after 215215.
Lemma inject u l : (u<6)%nat -> (l<6)%nat -> arg u=arg l -> u=l.
Proof.
 intros U B. destruct u as [|[|[|[|[|[|u]]]]]], l as [|[|[|[|[|[|l]]]]]];try lia;intros;try reflexivity;discriminate.
Qed.
Lemma direct init env s p n u q : DutTrace.legal init env s p -> (0<q<p)%nat ->
 NpcDeepLdIqTicket.circuit s p n u q -> flag (fst(s q)) (fire u)=true ->
 flag (fst(s(Nat.pred p))) (held u)=false ->
 q=Nat.pred p /\ selected (fst(s p)) u.
Proof.
 intros L Q C F S0.
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))) as [d H].
 destruct C as [[A (_&_&_&_&R&_)]|[[A [D _]]|[-> [_ [D _]]]]].
 - split;[|exact A]. destruct (Nat.eq_dec q (Nat.pred p)) as [E|E];[exact E|].
   rewrite (proj2 (R (Nat.pred p) ltac:(lia))) in S0. discriminate.
 - assert (B:(u<4)%nat) by (destruct u as [|[|[|[|u]]]];try lia;contradiction).
   rewrite (NpcDeepLdIqSplit.single _ _ H u B D) in F. discriminate.
 - change (flag (fst(s q)) 52756=true) in F. rewrite (NpcDeepLdIqSplit.serial _ _ H D) in F. discriminate.
Qed.
Lemma witnessed s k p n t m u a r :
 (u<6)%nat -> nth_error (rev WbRob.mapping) u=Some (win u,(a,r)) ->
 (S(S t)<=Nat.pred p)%nat -> emission s p n (Nat.pred p) u -> selected (fst(s p)) u ->
 data (fst(s(Nat.pred p))) (fst(s(S k))) u -> flag (fst(s p)) 53563=false ->
 GprOpIq.issue (PipelineDispatch.request n) s k p t m (win u) r.
Proof.
 intros U M T (_&_&F&Y&_) V [X Z] R.
 assert (A:PipelineDispatch.request n s t m (Nat.pred p) (arg u)).
 { split;[exact T|]. intros l B G. rewrite <-(inject _ _ U B G). exact Y. }
 unfold GprOpIq.issue. cbv zeta.
 assert (W:GprOpIq.live (PipelineDispatch.request n s t m (Nat.pred p))
   (fst(s(Nat.pred p))) (fst(s p)) (word (fst(s(S k))) 215200) (word (fst(s(S k))) 215215)
   (arg u) (CsrPathRowLaunch.emit u) (left u) (right u)) by exact (conj F (conj A (conj X (conj Z R)))).
 pose proof (f_equal (fun v:option (WbRob.winner * WbRob.lane) =>
    match v with Some (_,(_,route)) => ReadZero.id (ArbExec.result route) | _ => 0 end) M) as J.
 cbn beta iota in J. rewrite <-J. clear F Y A X Z R M J. destruct u as [|[|[|[|[|[|u]]]]]];[| | | | | |lia].
 - apply GprOpIq.lane0;[exact W|exact (proj1 V)].
 - apply GprOpIq.lane1;[exact W|exact V].
 - apply GprOpIq.lane2;[exact W|exact V].
 - apply GprOpIq.lane3;[exact W|exact V].
 - apply GprOpIq.lane4;exact W.
 - apply GprOpIq.lane5;exact W.
Qed.
End NpcDeepLdIqLaunch.
