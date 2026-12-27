From Coq Require Import List Bool Uint63.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutUnique HumaDutInitialOrderCore
  HumaDutInitialOrderPart0
  HumaDutInitialOrderPart1
  HumaDutInitialOrderPart2
  HumaDutInitialOrderPart3
  HumaDutInitialOrderPart4
  HumaDutInitialOrderPart5
  HumaDutInitialOrderPart6
  HumaDutInitialOrderPart7
  HumaDutInitialOrderPart8
  HumaDutInitialOrderPart9
  HumaDutInitialOrderPart10
  HumaDutInitialOrderPart11
  HumaDutInitialOrderPart12
  HumaDutInitialOrderPart13.
Import ListNotations.
Module InitialOrder.
Include OrderCore.
Import OrderSlice.
Lemma input_ok a t :
  (match a with Some u => same u t | None => false end)=true -> a=Some t.
Proof. destruct a as [u|];[intro E;now rewrite (equal _ _ E)|discriminate]. Qed.
Lemma start_ok : Unique.stream inputs Unique.Leaf=Some boot.
Proof. apply input_ok. vm_compute. reflexivity. Qed.
Lemma combine f t0 t1 t2 t3 t4 t5 t6 t7 t8 t9 t10 t11 t12 t13 t14 :
  stream f cells_part0 t0=Some t1 ->
  stream f cells_part64 t1=Some t2 ->
  stream f cells_part128 t2=Some t3 ->
  stream f cells_part192 t3=Some t4 ->
  stream f cells_part256 t4=Some t5 ->
  stream f cells_part320 t5=Some t6 ->
  stream f cells_part384 t6=Some t7 ->
  stream f cells_part448 t7=Some t8 ->
  stream f cells_part512 t8=Some t9 ->
  stream f cells_part576 t9=Some t10 ->
  stream f cells_part640 t10=Some t11 ->
  stream f cells_part704 t11=Some t12 ->
  stream f cells_part768 t12=Some t13 ->
  stream f cells_part832 t13=Some t14 ->
  stream f cells t0=Some t14.
Proof.
  intros A B C D E F G H I J K L M N.
  unfold cells,chunk0,chunk1,chunk2,chunk3,chunk4,chunk5,chunk6,chunk7.
  cbn [List.concat]. rewrite !app_nil_r, <- !app_assoc.
  rewrite OrderSlice.append,A,
    OrderSlice.append,B,
    OrderSlice.append,C,
    OrderSlice.append,D,
    OrderSlice.append,E,
    OrderSlice.append,F,
    OrderSlice.append,G,
    OrderSlice.append,H,
    OrderSlice.append,I,
    OrderSlice.append,J,
    OrderSlice.append,K,
    OrderSlice.append,L,
    OrderSlice.append,M. exact N.
Qed.
Lemma clocks : stream registers cells boot=Some (tree 66%uint63).
Proof.
  exact (combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 
    (proj1 ordered_0)
    (proj1 ordered_1)
    (proj1 ordered_2)
    (proj1 ordered_3)
    (proj1 ordered_4)
    (proj1 ordered_5)
    (proj1 ordered_6)
    (proj1 ordered_7)
    (proj1 ordered_8)
    (proj1 ordered_9)
    (proj1 ordered_10)
    (proj1 ordered_11)
    (proj1 ordered_12)
    (proj1 ordered_13)).
Qed.
Lemma gates : stream check cells (tree 66%uint63)=Some (tree 80%uint63).
Proof.
  exact (combine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 
    (proj2 ordered_0)
    (proj2 ordered_1)
    (proj2 ordered_2)
    (proj2 ordered_3)
    (proj2 ordered_4)
    (proj2 ordered_5)
    (proj2 ordered_6)
    (proj2 ordered_7)
    (proj2 ordered_8)
    (proj2 ordered_9)
    (proj2 ordered_10)
    (proj2 ordered_11)
    (proj2 ordered_12)
    (proj2 ordered_13)).
Qed.
Lemma ordered : audit=true.
Proof.
  unfold audit. rewrite start_ok,clocks,gates. vm_compute. reflexivity.
Qed.
End InitialOrder.
