From Coq Require Import List ZArith.
From Huma Require Import HumaDutStq HumaDutStqCommit.
Import ListNotations Stq StqCommit.
Local Open Scope Z_scope.
Definition dec0 := Decode
  (Pin 114531 218 297) (Pin 114532 218 298) (Pin 114533 218 299)
  (Pin 114534 222 268) (Pin 114535 247 158) (Pin 114536 298 936)
  [((Pin 114684 218 301),(Pin 114540 302 752));
   ((Pin 114541 218 300),(Pin 114542 306 472))].
Lemma dec0_ok : cert 0 dec0.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition dec1 := Decode
  (Pin 114543 218 701) (Pin 114544 218 702) (Pin 114545 218 703)
  (Pin 114546 225 15) (Pin 114547 247 183) (Pin 114549 298 937)
  [((Pin 114690 309 225),(Pin 114552 316 53));
   ((Pin 114553 218 704),(Pin 114554 322 752));
   ((Pin 114538 306 473),(Pin 114556 325 200));
   ((Pin 114685 306 474),(Pin 114557 329 483))].
Lemma dec1_ok : cert 1 dec1.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition dec2 := Decode
  (Pin 114558 219 85) (Pin 114559 219 86) (Pin 114560 219 87)
  (Pin 114561 228 15) (Pin 114562 247 206) (Pin 114563 298 938)
  [((Pin 114697 316 52),(Pin 114566 322 750));
   ((Pin 114567 219 88),(Pin 114569 325 199));
   ((Pin 114538 306 473),(Pin 114570 329 482));
   ((Pin 114685 306 474),(Pin 114571 334 163));
   ((Pin 114551 306 475),(Pin 114572 339 324));
   ((Pin 114691 316 54),(Pin 114574 343 160))].
Lemma dec2_ok : cert 2 dec2.
Proof. vm_compute. repeat constructor;discriminate. Qed.
Definition dec3 := Decode
  (Pin 114575 219 490) (Pin 114576 219 491) (Pin 114577 219 492)
  (Pin 114578 231 15) (Pin 114579 247 229) (Pin 114580 298 939)
  [((Pin 114703 322 749),(Pin 114583 325 197));
   ((Pin 114584 219 493),(Pin 114585 329 481));
   ((Pin 114538 306 473),(Pin 114586 334 162));
   ((Pin 114685 306 474),(Pin 114588 339 323));
   ((Pin 114551 306 475),(Pin 114589 343 159));
   ((Pin 114691 316 54),(Pin 114590 346 106));
   ((Pin 114565 306 476),(Pin 114592 348 262));
   ((Pin 114698 322 751),(Pin 114593 352 216))].
Lemma dec3_ok : cert 3 dec3.
Proof. vm_compute. repeat constructor;discriminate. Qed.
