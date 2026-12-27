From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.

From Huma Require Import HumaDutStqStaResult.

From Huma Require Import HumaDutStqStaRequest HumaDutStqStaTrRows.
From Huma Require Import HumaDutStqFastTypeQBReplay.
From Huma Require Import HumaDutStqFastTypeQBTarget.
From Huma Require Import HumaDutStqFastTypeQBChoice.
Module StqFastTypeQBPort.

Import StqStaRequest StqFastTypeQBTarget StqFastTypeQBChoice.
Definition zero_on := Pin 282269 501 759.
Definition zero_ix := Pin 282268 501 758.
Definition fall (e:bool) p w:=if e then ref p else RV.lit w 0.
Record bus := Bus { path:StqStaRequest.path; final:StqFastTypeQBTarget.path;
 y1:pin;z1:pin;y2:pin;z2:pin;f1:pin;f2:pin }.
Definition t0:=Bus a0 p0 (Pin 282266 503 770) (Pin 282265 503 769) (Pin 282263 504 515) (Pin 282262 504 514) (Pin 96021 502 299) (Pin 96023 502 858).
Definition t1:=Bus a1 p1 (Pin 282255 503 773) (Pin 282254 503 772) (Pin 282252 504 518) (Pin 282251 504 517) (Pin 96027 502 300) (Pin 96030 502 859).
Definition t2:=Bus a2 p2 (Pin 282244 503 776) (Pin 282243 503 775) (Pin 282241 504 521) (Pin 282240 504 520) (Pin 96034 502 301) (Pin 96036 502 860).

Definition act k r i := at_pin k 1 /\ at_pin r 1 /\
 drives k 1 (VExprBinOp VBinLAnd (StqUpdate.slice valid 3 i 1) (ref r)).
Definition replay := Pin 247232 856 722.
Definition cert b :=
 let a:=path b in let p:=final b in
 act (branch1 a) (f1 b) 1 /\ act (branch2 a) (f2 b) 2 /\ at_pin (defer a) 1 /\
 choice (y1 b) (z1 b) (ref (branch1 a)) (tag 1) (fall (low a) zero_on 1) (fall (low a) zero_ix 6) /\
 choice (y2 b) (z2 b) (ref (branch2 a)) (tag 2) (ref (y1 b)) (ref (z1 b)) /\
 choice (enabled p) (address p) (ref (defer a)) replay (ref (y2 b)) (ref (z2 b)).
Lemma checked :
 choice zero_on zero_ix (StqUpdate.slice valid 3 0 1) (tag 0) (RV.lit 1 0) (RV.lit 6 0) /\
 at_pin (tag 0) 6 /\ at_pin (tag 1) 6 /\ at_pin (tag 2) 6 /\ at_pin replay 6 /\
 cert t0 /\ cert t1 /\ cert t2.
Proof. vm_compute;repeat constructor. Qed.
Lemma chosen start env s j b :
 DutTrace.legal start env s j -> (b=t0 \/ b=t1 \/ b=t2) ->
 let st:=fst (s j) in let p:=final b in
 flag_of st (enabled p)=true -> source st (word st (id (address p))).
Proof.
 intros L B st p E. destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 destruct checked as (Z0&X0&X1&X2&XR&C0&C1&C2).
 assert (D:cert b /\ valid_p p /\ StqFastTypeQBReplay.in_range (path b)).
 { unfold p. destruct StqFastTypeQBTarget.pins as [Z [W R]].
   destruct B as [-> | [-> | -> ]].
   - exact (conj C0 (conj Z (or_introl eq_refl))).
   - exact (conj C1 (conj W (or_intror (or_introl eq_refl)))).
   - exact (conj C2 (conj R (or_intror (or_intror eq_refl)))). }
 destruct D as [[[U1 [R1 K1]] [[U2 [R2 K2]] [U [Y1 [Y2 Y]]]]] [[S T] A]].
 assert (F:carries d st (fall (low (path b)) zero_on 1) (fall (low (path b)) zero_ix 6)).
 { unfold fall. destruct (low (path b));[|apply off].
   refine (push d st H _ _ _ _ _ _ _ Z0 (read _ _ H 0 ltac:(lia)) X0 _ (off _ _)).
   intro V. right. exists 0. split;[lia|exact (conj V eq_refl)]. }
 assert (J:forall i k r,0<=i<3 -> act k r i ->
   flag_of st k=true -> source st (word st (id (tag i)))).
 { intros i k r I [P [Q W]] V. right. exists i. exact (conj I (conj (aligned _ _ H _ _ _ P Q I W V) eq_refl)). }
 pose proof (push _ _ H _ _ _ _ _ _ _ Y1 (enabled_bit _ _ H _ U1) X1
    (J 1 _ _ ltac:(lia) (conj U1 (conj R1 K1))) F) as W1.
 pose proof (push _ _ H _ _ _ _ _ _ _ Y2 (enabled_bit _ _ H _ U2) X2
    (J 2 _ _ ltac:(lia) (conj U2 (conj R2 K2))) W1) as W2.
 refine (completed _ _ H p S T _ E).
 refine (push _ _ H _ _ _ _ _ _ _ Y (enabled_bit _ _ H _ U) XR _ W2).
 intro V. left. exact (StqFastTypeQBReplay.accepted _ _ _ _ _ L A V).
Qed.
Theorem received start env s j q v :
 DutTrace.legal start env s j -> 0<=q<64 ->
 StqStaResult.returned env s j q=Some v -> source (fst (s j)) q.
Proof.
 intros L Q V. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 assert (D:forall b,(b=t0 \/ b=t1 \/ b=t2) -> flag_of (fst (s j)) (hit (final b) (StqStaTrRows.gates q))=true ->
   source (fst (s j)) q).
 { intros b B E. assert (P:final b=p0 \/ final b=p1 \/ final b=p2)
     by (destruct B as [-> | [-> | -> ]];[left|right;left|right;right];reflexivity).
   destruct (decode _ _ _ _ H Q P E) as [M R]. rewrite <- R. exact (chosen _ _ _ _ _ L B M). }
 unfold StqStaResult.returned,StqStaResult.grant in V.
 destruct (flag_of _ (StqStaTrRows.h2 _)) eqn:T2;[exact (D t2 (or_intror (or_intror eq_refl)) T2)|].
 destruct (flag_of _ (StqStaTrRows.h1 _)) eqn:T1;[exact (D t1 (or_intror (or_introl eq_refl)) T1)|].
 destruct (flag_of _ (StqStaTrRows.h0 _)) eqn:T0;[exact (D t0 (or_introl eq_refl) T0)|discriminate].
Qed.
End StqFastTypeQBPort.
