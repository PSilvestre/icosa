domain: "{ A[i] : 0 <= i < 6 }"
child:
  set:
  - filter: "{ A[i] : i mod 2 = 0 }"
    child:
      mark: "evens"
      child:
        schedule: "[{ A[i] -> [i] }]"
        permutable: 1
        coincident: [ 1 ]
        options: "{ unroll[0] }"
  - filter: "{ A[i] : i mod 2 = 1 }"
    child:
      schedule: "[{ A[i] -> [-i] }]"
