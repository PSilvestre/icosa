domain: "{ A[i,j] : 0 <= i < 5 and 0 <= j < 5 }"
child:
  schedule: "[{ A[i,j] -> [i] }]"
  child:
    schedule: "[{ A[i,j] -> [j] }]"
    options: "{ isolate[[i] -> [j]] : 0 <= i < 4 and 0 <= j < 4 }"
